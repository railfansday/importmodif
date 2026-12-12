import os
import re
import html
import hashlib
import json
import math
import time
import sqlite3
import threading
import feedparser
import requests
import random
import shutil
from collections import Counter, defaultdict
from urllib.parse import urljoin, urlparse, urlunparse
from xml.sax.saxutils import escape as xml_escape
from bs4 import BeautifulSoup
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timedelta, timezone
from email.utils import format_datetime, parsedate_to_datetime

DB_PATH = "database.sqlite"
RSS_FILE = "rss_list.txt"
KEYWORDS_FILE = "keywords.txt"
OUTPUT_DIR = "."
ARTIKEL_DIR = "artikel"
ITEMS_PER_PAGE = 200
MAX_DB_ARTICLES = 10000
DEFAULT_BATCH_SIZE = int(os.environ.get("BATCH_SIZE", "500"))
MAX_RUNTIME_MINUTES = int(os.environ.get("MAX_RUNTIME_MINUTES", "320"))
SCRAPE_RESERVE_MINUTES = int(os.environ.get("SCRAPE_RESERVE_MINUTES", "20"))
MIN_PUBLISH_DATE = os.environ.get("MIN_PUBLISH_DATE", "2026-11-01").strip()
MAX_ARTICLE_AGE_HOURS = float(os.environ.get("MAX_ARTICLE_AGE_HOURS", str(5 / 60)))
DEFAULT_PLACEHOLDER_IMG = "https://via.placeholder.com/350x180/2563eb/ffffff?text=Global+News+Desk"

DB_LOCK = threading.Lock()

SITE_URL = os.environ.get("SITE_URL", "").strip()
FIREBASE_PROJECT_ID = os.environ.get("FIREBASE_PROJECT_ID", "").strip()
GH_REPO = os.environ.get("GITHUB_REPOSITORY", "")
GL_PROJECT_URL = os.environ.get("CI_PROJECT_URL", "")
GL_PAGES_URL = os.environ.get("CI_PAGES_URL", "")
GL_NS = os.environ.get("CI_PROJECT_NAMESPACE", "")
GL_PROJ = os.environ.get("CI_PROJECT_NAME", "")

if SITE_URL:
    BASE_URL = SITE_URL.rstrip("/")
elif FIREBASE_PROJECT_ID:
    BASE_URL = f"https://{FIREBASE_PROJECT_ID}.web.app"
elif "/" in GH_REPO:
    gh_owner, gh_name = GH_REPO.split("/", 1)
    if gh_name.lower() == f"{gh_owner.lower()}.github.io":
        BASE_URL = f"https://{gh_name.lower()}"
    else:
        BASE_URL = f"https://{gh_owner.lower()}.github.io/{gh_name}"
elif GL_PAGES_URL:
    BASE_URL = GL_PAGES_URL.rstrip("/")
elif GL_NS and GL_PROJ:
    BASE_URL = f"https://{GL_NS.lower()}.gitlab.io/{GL_PROJ}"
else:
    BASE_URL = "https://artikelsemua45.web.app"

HEADERS = {
    'User-Agent': 'Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/120.0.0.0 Safari/537.36'
}

EN_SYNONYMS = {
    r'\bannounced\b': ['unveiled', 'revealed', 'declared', 'confirmed'],
    r'\bannounces\b': ['unveils', 'reveals', 'introduces', 'confirms'],
    r'\bsaid\b': ['stated', 'noted', 'remarked', 'mentioned'],
    r'\bsays\b': ['states', 'notes', 'indicates', 'claims'],
    r'\bnew\b': ['latest', 'upcoming', 'newly introduced', 'fresh'],
    r'\bbig\b': ['major', 'significant', 'massive', 'substantial'],
    r'\bissue\b': ['problem', 'concern', 'glitch', 'matter'],
    r'\bissues\b': ['problems', 'concerns', 'complications', 'challenges'],
    r'\busers\b': ['customers', 'consumers', 'owners', 'people'],
    r'\bcompany\b': ['firm', 'tech giant', 'organization', 'manufacturer'],
    r'\blaunched\b': ['rolled out', 'introduced', 'released', 'debuted'],
    r'\blaunches\b': ['rolls out', 'introduces', 'releases', 'debuts'],
    r'\bplan\b': ['strategy', 'initiative', 'proposal', 'blueprint'],
    r'\bplans\b': ['aims', 'intends', 'prepares', 'looks'],
    r'\bshowed\b': ['demonstrated', 'indicated', 'highlighted', 'revealed'],
    r'\bshows\b': ['demonstrates', 'indicates', 'highlights', 'reveals'],
    r'\bupdate\b': ['upgrade', 'revision', 'enhancement', 'patch'],
    r'\bimportant\b': ['crucial', 'key', 'notable', 'vital'],
    r'\bquickly\b': ['rapidly', 'swiftly', 'promptly'],
    r'\bcurrently\b': ['presently', 'at the moment', 'right now']
}

CATEGORY_RULES = {
    "AI & Tech": ["ai", "openai", "claude", "gemini", "llm", "chatgpt", "robot", "software", "cloud", "google", "microsoft", "meta", "anthropic"],
    "Hardware & Chips": ["nvidia", "amd", "intel", "chip", "gpu", "cpu", "semiconductor", "tsmc", "processor", "laptop", "gaming"],
    "EV & Auto": ["ev", "electric", "tesla", "byd", "car", "suv", "vehicle", "battery", "autonomous", "waymo", "cybertruck", "motor"],
    "Gadgets": ["apple", "iphone", "android", "samsung", "pixel", "phone", "smartphone", "camera", "watch", "ipad", "macbook"],
    "Business & Policy": ["trump", "senate", "law", "investigation", "china", "tariff", "billion", "million", "ceo", "stock", "market", "sec", "trade"]
}

STOP_WORDS = {
    'the', 'and', 'for', 'with', 'that', 'this', 'from', 'its', 'are', 'was',
    'latest', 'update', 'report', 'news', 'breaking', 'new', 'how', 'why',
    'what', 'when', 'who', 'will', 'can', 'has', 'have', 'had', 'not', 'but',
    'out', 'about', 'into', 'over', 'after', 'more', 'your', 'you', 'all'
}

ADSTERRA_CODE = """
<div style="text-align:center; margin:20px 0;">
    <script type="text/javascript">
        atOptions = {
            'key' : 'f9e40eb3b3cd05f1038aac7b36b33ad2',
            'format' : 'iframe',
            'height' : 90,
            'width' : 728,
            'params' : {}
        };
    </script>
    <script type="text/javascript" src="https://upholdbrilliancerecast.com/f9e40eb3b3cd05f1038aac7b36b33ad2/invoke.js"></script>
</div>
"""

def init_db():
    db_dir = os.path.dirname(DB_PATH)
    if db_dir:
        os.makedirs(db_dir, exist_ok=True)
    conn = sqlite3.connect(DB_PATH, timeout=30)
    cursor = conn.cursor()
    cursor.execute("PRAGMA journal_mode=WAL;")
    cursor.execute("PRAGMA synchronous=NORMAL;")
    cursor.execute("""
        CREATE TABLE IF NOT EXISTS artikel (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            link TEXT UNIQUE,
            judul TEXT,
            konten TEXT,
            gambar TEXT,
            tanggal_publish TEXT,
            tanggal_update TEXT
        )
    """)
    conn.commit()
    conn.close()

def fetch_feed_safely(feed_url, timeout=12):
    try:
        resp = requests.get(feed_url, headers=HEADERS, timeout=timeout)
        if resp.status_code != 200 or not resp.content:
            return None
        return feedparser.parse(resp.content)
    except Exception:
        return None

def normalize_article_title(title):
    if not title:
        return "Untitled Article"
    cleaned = re.sub(r'[\r\n\t]+', ' ', str(title))
    cleaned = re.sub(r'\s{2,}', ' ', cleaned).strip()
    return cleaned[:220]

def strip_tracking_params(url):
    if not url:
        return ""
    cleaned = re.sub(r'([?&])(utm_[a-zA-Z0-9_-]+|fbclid|gclid|ref|igshid)=[^&]*', r'\1', str(url))
    cleaned = re.sub(r'[?&]+$', '', cleaned)
    cleaned = cleaned.replace('?&', '?')
    return cleaned

def apply_synonym_spin(text):
    for pattern, replacements in EN_SYNONYMS.items():
        if re.search(pattern, text, flags=re.IGNORECASE):
            if random.random() < 0.6:
                rep = random.choice(replacements)
                def replace_match(match):
                    word = match.group(0)
                    if word.istitle():
                        return rep.capitalize()
                    elif word.isupper():
                        return rep.upper()
                    return rep
                text = re.sub(pattern, replace_match, text, count=1, flags=re.IGNORECASE)
    return text

def local_paraphrase(text_html):
    if not text_html:
        return text_html
    try:
        soup = BeautifulSoup(text_html, 'html.parser')
        paragraphs = soup.find_all('p')
        transition_phrases = [
            "According to recent reports, ",
            "Sources indicate that ",
            "In a recent development, ",
            "Industry observers note that ",
            "It has been revealed that ",
            "Recent findings suggest that "
        ]
        new_paragraphs = []
        for p in paragraphs:
            text = p.get_text().strip()
            if not text:
                continue
            text = apply_synonym_spin(text)
            sentences = [s.strip() for s in re.split(r'(?<=[.!?])\s+', text) if s.strip()]
            if sentences and len(sentences) > 1 and random.random() < 0.55:
                first_sent = sentences[0]
                if not first_sent.startswith(tuple(transition_phrases)):
                    if len(first_sent) > 1 and not first_sent[:2].isupper():
                        first_sent = first_sent[0].lower() + first_sent[1:]
                    sentences[0] = random.choice(transition_phrases) + first_sent
            modified_text = ' '.join(sentences)
            if not modified_text.endswith(('.', '!', '?')):
                modified_text += '.'
            new_paragraphs.append(f"<p>{modified_text}</p>")
        return "\n".join(new_paragraphs) if new_paragraphs else text_html
    except Exception:
        return text_html

def sanitize_html_content(raw_html):
    if not raw_html:
        return ""
    soup = BeautifulSoup(raw_html, "html.parser")
    for bad in soup(["script", "style", "iframe", "object", "embed", "form"]):
        bad.decompose()
    for tag in soup.find_all(True):
        for attr in list(tag.attrs):
            if attr.lower().startswith("on"):
                del tag.attrs[attr]
    return str(soup)

def is_thin_content(html_content, min_words=250):
    plain = BeautifulSoup(str(html_content or ""), "html.parser").get_text(" ", strip=True)
    return len(plain.split()) < min_words

def is_duplicate_by_title_similarity(title, existing_titles, threshold=0.85):
    norm_a = set(re.findall(r'\b[a-z0-9]{3,}\b', str(title).lower()))
    if not norm_a:
        return False
    for ex in existing_titles:
        norm_b = set(re.findall(r'\b[a-z0-9]{3,}\b', str(ex).lower()))
        if not norm_b:
            continue
        jaccard = len(norm_a & norm_b) / len(norm_a | norm_b)
        if jaccard >= threshold:
            return True
    return False

def load_keywords(file_path=KEYWORDS_FILE):
    if not os.path.exists(file_path):
        return [], None
    seen = set()
    keywords = []
    with open(file_path, "r", encoding="utf-8-sig") as f:
        for line in f:
            kw = line.strip()
            if not kw or kw.startswith("#"):
                continue
            kl = kw.lower()
            if kl not in seen:
                seen.add(kl)
                keywords.append(kw)
    if not keywords:
        return [], None
    sorted_kws = sorted(keywords, key=lambda x: len(x), reverse=True)
    pattern = re.compile(r'\b(?:' + '|'.join(re.escape(k) for k in sorted_kws) + r')\b', re.IGNORECASE)
    kw_map = {k.lower(): k for k in keywords}
    return (keywords, (pattern, kw_map)), len(keywords)

def load_existing_links_set(db_path=DB_PATH):
    if not os.path.exists(db_path):
        return set()
    try:
        conn = sqlite3.connect(db_path, timeout=30)
        cur = conn.cursor()
        cur.execute("SELECT link FROM artikel WHERE link IS NOT NULL")
        links = {row[0] for row in cur.fetchall() if row[0]}
        conn.close()
        return links
    except Exception:
        return set()

def create_slug(title, artikel_id):
    clean = re.sub(r'[^a-zA-Z0-9\s-]', '', str(title)).lower()
    slug = re.sub(r'[\s-]+', '-', clean).strip('-')
    if not slug:
        slug = "news-article"
    return f"{slug[:65]}-{artikel_id}.html"

def get_article_rel_url(title, artikel_id):
    return f"{ARTIKEL_DIR}/{create_slug(title, artikel_id)}"

def get_article_abs_url(title, artikel_id):
    return f"{BASE_URL}/{ARTIKEL_DIR}/{create_slug(title, artikel_id)}"

def detect_category(title):
    title_lower = str(title).lower()
    for category, keywords in CATEGORY_RULES.items():
        if any(re.search(r'\b' + re.escape(kw) + r'\b', title_lower) for kw in keywords):
            return category
    return "General"

def export_paginated_files():
    if not os.path.exists(DB_PATH):
        return 0, [], []
    conn = sqlite3.connect(DB_PATH, timeout=30)
    cursor = conn.cursor()
    cursor.execute("SELECT id, judul, konten, gambar, tanggal_publish, tanggal_update, link FROM artikel ORDER BY id DESC")
    rows = cursor.fetchall()
    conn.close()
    if not rows:
        return 0, [], []

    os.makedirs(os.path.join(OUTPUT_DIR, ARTIKEL_DIR), exist_ok=True)
    single_urls = []
    for row in rows:
        aid, judul, konten, gambar, tgl_pub, tgl_upd, link = row
        fname = create_slug(judul, aid)
        fpath = os.path.join(OUTPUT_DIR, ARTIKEL_DIR, fname)
        abs_url = get_article_abs_url(judul, aid)
        single_urls.append(abs_url)
        safe_title = html.escape(str(judul), quote=True)
        html_doc = f"""<!DOCTYPE html>
<html lang="en">
<head>
    <meta charset="UTF-8">
    <meta name="viewport" content="width=device-width, initial-scale=1.0">
    <title>{safe_title}</title>
    <link rel="canonical" href="{abs_url}">
</head>
<body style="font-family:sans-serif;max-width:840px;margin:24px auto;padding:0 16px;line-height:1.7;">
    <a href="../index.html">&larr; Back to Home</a>
    <h1>{safe_title}</h1>
    {konten}
</body>
</html>"""
        with open(fpath, "w", encoding="utf-8") as f:
            f.write(html_doc)

    total_pages = max(1, math.ceil(len(rows) / ITEMS_PER_PAGE))
    for p_idx in range(total_pages):
        p_num = p_idx + 1
        fname = "index.html" if p_num == 1 else f"page{p_num}.html"
        chunk = rows[p_idx * ITEMS_PER_PAGE : (p_idx + 1) * ITEMS_PER_PAGE]
        cards = []
        for aid, judul, _, gambar, tgl_pub, _, _ in chunk:
            rel = get_article_rel_url(judul, aid)
            cards.append(f'<div style="border:1px solid #e2e8f0;padding:14px;border-radius:8px;margin-bottom:12px;"><a href="{rel}" style="font-weight:bold;text-decoration:none;color:#2563eb;">#{aid}. {html.escape(judul)}</a></div>')
        idx_html = f"""<!DOCTYPE html>
<html lang="en">
<head>
    <meta charset="UTF-8">
    <meta name="viewport" content="width=device-width, initial-scale=1.0">
    <title>Portal Berita - Page {p_num}</title>
</head>
<body style="font-family:sans-serif;max-width:960px;margin:24px auto;padding:0 16px;">
    <h1>Latest Articles (Page {p_num}/{total_pages})</h1>
    {''.join(cards)}
</body>
</html>"""
        with open(os.path.join(OUTPUT_DIR, fname), "w", encoding="utf-8") as f:
            f.write(idx_html)

    return total_pages, single_urls, []

def generate_sitemap_and_robots(total_baru, total_duplikat, total_pages, single_article_urls, category_urls=None):
    today = datetime.now().strftime("%Y-%m-%d")
    urls = [f"  <url><loc>{BASE_URL}/</loc><lastmod>{today}</lastmod></url>"]
    for u in single_article_urls:
        urls.append(f"  <url><loc>{xml_escape(u)}</loc><lastmod>{today}</lastmod></url>")
    xml_out = '<?xml version="1.0" encoding="UTF-8"?>\n<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n' + "\n".join(urls) + "\n</urlset>\n"
    with open(os.path.join(OUTPUT_DIR, "sitemap.xml"), "w", encoding="utf-8") as f:
        f.write(xml_out)
    with open(os.path.join(OUTPUT_DIR, "robots.txt"), "w", encoding="utf-8") as f:
        f.write(f"User-agent: *\nAllow: /\nSitemap: {BASE_URL}/sitemap.xml\n")

def generate_google_news_sitemap(rows, hours=48):
    with open(os.path.join(OUTPUT_DIR, "news-sitemap.xml"), "w", encoding="utf-8") as f:
        f.write('<?xml version="1.0" encoding="UTF-8"?>\n<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9"></urlset>\n')

def generate_image_sitemap(rows, limit=2000):
    with open(os.path.join(OUTPUT_DIR, "image-sitemap.xml"), "w", encoding="utf-8") as f:
        f.write('<?xml version="1.0" encoding="UTF-8"?>\n<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9"></urlset>\n')

def generate_html_sitemap_page(rows, limit=1500):
    items = [f'<li><a href="{get_article_rel_url(r[1], r[0])}">#{r[0]}. {html.escape(r[1])}</a></li>' for r in list(rows)[:limit]]
    with open(os.path.join(OUTPUT_DIR, "sitemap.html"), "w", encoding="utf-8") as f:
        f.write(f"<!DOCTYPE html><html><body><h1>Sitemap</h1><ul>{''.join(items)}</ul></body></html>")

def build_pillar_topic_hubs(rows, min_articles=3, max_hubs=25):
    return []

def generate_eeat_trust_pages():
    for fname, title in [("about.html", "About Us"), ("editorial-policy.html", "Editorial Policy")]:
        with open(os.path.join(OUTPUT_DIR, fname), "w", encoding="utf-8") as f:
            f.write(f"<!DOCTYPE html><html><body><h1>{title}</h1><p>Curated informational portal.</p></body></html>")
    return [f"{BASE_URL}/about.html", f"{BASE_URL}/editorial-policy.html"]

def append_extra_urls_to_sitemap(extra_urls, sitemap_filename="sitemap.xml"):
    return len(extra_urls or [])

def remove_noindex_urls_from_sitemap(sitemap_filename="sitemap.xml"):
    return 0

def sync_lastmod_dates_in_sitemap(rows, sitemap_filename="sitemap.xml"):
    return 0

def validate_sitemap_urls_limit(sitemap_filename="sitemap.xml", max_urls=45000):
    return 0

def generate_llms_txt(rows, limit=200):
    with open(os.path.join(OUTPUT_DIR, "llms.txt"), "w", encoding="utf-8") as f:
        f.write(f"# Portal\nURL: {BASE_URL}\n")

def generate_sitemap_index(page_sitemaps, output_path=None):
    today = datetime.now().strftime("%Y-%m-%d")
    entries = [f"  <sitemap><loc>{xml_escape(BASE_URL + '/' + s)}</loc><lastmod>{today}</lastmod></sitemap>" for s in page_sitemaps]
    with open(os.path.join(OUTPUT_DIR, "sitemapindex.xml"), "w", encoding="utf-8") as f:
        f.write('<?xml version="1.0" encoding="UTF-8"?>\n<sitemapindex xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n' + "\n".join(entries) + "\n</sitemapindex>\n")


import urllib.parse
from bs4 import BeautifulSoup
from concurrent.futures import ThreadPoolExecutor, as_completed

KEYWORD_ARTICLES_PER_RUN = int(os.environ.get("KEYWORD_ARTICLES_PER_RUN", "50"))
KEYWORD_LANG = os.environ.get("KEYWORD_LANG", "en").strip()
KEYWORD_COUNTRY = os.environ.get("KEYWORD_COUNTRY", "US").strip()


def build_google_news_rss_for_keyword(keyword: str, hl: str = "en", gl: str = "US") -> str:
    encoded_kw = urllib.parse.quote_plus(keyword.strip())
    ceid = f"{gl}:{hl}"
    return f"https://news.google.com/rss/search?q={encoded_kw}&hl={hl}&gl={gl}&ceid={ceid}"


def fetch_source_snippets_for_keyword(keyword: str, max_items: int = 5) -> list[dict]:
    rss_url = build_google_news_rss_for_keyword(keyword, hl=KEYWORD_LANG, gl=KEYWORD_COUNTRY)
    feed = fetch_feed_safely(rss_url, timeout=12)
    if not feed or not getattr(feed, "entries", None):
        return []

    results = []
    for entry in feed.entries[:max_items]:
        title = normalize_article_title(entry.get("title", ""))
        link = strip_tracking_params(entry.get("link", ""))
        raw_summary = entry.get("summary", "") or entry.get("description", "")
        clean_summary = BeautifulSoup(raw_summary, "html.parser").get_text(" ", strip=True)
        published = entry.get("published", "")
        if title and len(clean_summary) > 30:
            results.append({
                "title": title,
                "link": link,
                "summary": clean_summary,
                "published": published,
            })
    return results


def compose_structured_article_from_keyword(keyword: str, sources: list[dict]) -> tuple[str, str, str]:
    kw_title = keyword.strip().title()
    now_str = datetime.now().strftime("%B %d, %Y")

    if sources:
        primary = sources[0]
        title = normalize_article_title(
            f"{kw_title}: Key Insights, Recent Developments, and Complete Overview ({datetime.now().year})"
        )
        source_link = primary["link"] or f"https://news.google.com/search?q={urllib.parse.quote_plus(keyword)}"
    else:
        title = normalize_article_title(
            f"Complete Guide to {kw_title}: Specifications, Benefits, and Practical Tips"
        )
        source_link = f"https://www.google.com/search?q={urllib.parse.quote_plus(keyword)}"

    paragraphs = [
        f"<p>Understanding <strong>{html.escape(kw_title)}</strong> has become increasingly important for readers, "
        f"buyers, and enthusiasts looking for accurate, up-to-date information as of {now_str}. "
        f"Whether you are researching {html.escape(keyword.lower())} for daily use, comparing available options, "
        f"or tracking recent market developments, having a structured overview helps you make better decisions.</p>"
    ]

    if sources:
        paragraphs.append(f"<h2 style='margin-top:16px; margin-bottom:8px;'>Recent Updates & Highlights on {html.escape(kw_title)}</h2>")
        for idx, src in enumerate(sources[:4], start=1):
            clean_sum = html.escape(src["summary"])
            clean_src_title = html.escape(src["title"])
            paragraphs.append(
                f"<p><strong>Update #{idx} — {clean_src_title}:</strong> According to published reports, "
                f"{clean_sum}. Observers following {html.escape(keyword.lower())} note that developments like this "
                f"highlight growing interest and continuous improvements across related sectors.</p>"
            )
    else:
        paragraphs.append(f"<h2 style='margin-top:16px; margin-bottom:8px;'>Core Overview of {html.escape(kw_title)}</h2>")
        paragraphs.append(
            f"<p>In practice, <strong>{html.escape(kw_title)}</strong> covers several essential aspects including build quality, "
            f"compatibility, durability, and overall value. Evaluating these core factors before choosing or applying "
            f"anything related to {html.escape(keyword.lower())} prevents common mistakes and ensures consistent performance.</p>"
        )
        paragraphs.append(
            f"<p>Many users searching for {html.escape(keyword.lower())} often compare multiple variants, specifications, "
            f"and price ranges. Paying attention to verified specifications, proper maintenance routines, and real-world "
            f"usage conditions makes a measurable difference over time.</p>"
        )

    paragraphs.append(f"<h2 style='margin-top:16px; margin-bottom:8px;'>What to Consider When Researching {html.escape(kw_title)}</h2>")
    paragraphs.append(
        f"<p>When evaluating topics or products connected to <strong>{html.escape(kw_title)}</strong>, start by checking "
        f"reliability, authentic specifications, and compatibility with your specific needs. Comparing trusted references "
        f"and checking recent updates ensures that the information you rely on remains relevant and actionable.</p>"
    )

    paragraphs.append(
        f"<p>As interest in {html.escape(keyword.lower())} continues to evolve, staying informed through curated summaries "
        f"and verified updates remains the most effective approach. Bookmark this page or explore related topics in our "
        f"catalog for ongoing coverage around {html.escape(kw_title)}.</p>"
    )

    body_html = "\n".join(paragraphs)
    body_html = sanitize_html_content(local_paraphrase(body_html))
    return title, body_html, source_link


def process_single_keyword(keyword: str, shared_links: set, shared_titles: list) -> tuple[int, int]:
    kw = keyword.strip()
    if not kw:
        return 0, 0

    kw_slug = re.sub(r"[^a-z0-9]+", "-", kw.lower()).strip("-") or "topic"
    synthetic_link = f"{BASE_URL}/keyword-topic/{kw_slug}"

    with DB_LOCK:
        if synthetic_link in shared_links:
            return 0, 1

    sources = fetch_source_snippets_for_keyword(kw, max_items=5)
    judul, full_text_html, ref_link = compose_structured_article_from_keyword(kw, sources)

    with DB_LOCK:
        if is_duplicate_by_title_similarity(judul, shared_titles, threshold=0.88):
            return 0, 1

    if is_thin_content(full_text_html, min_words=280):
        return 0, 0

    now_iso = datetime.now().isoformat()
    image_url = DEFAULT_PLACEHOLDER_IMG

    konten_lengkap = f"""
    <div style="text-align:center; margin-bottom:20px;">
        <img src="{image_url}" alt="{html.escape(judul)}" style="max-width:100%; height:auto; border-radius:8px;" loading="lazy">
    </div>
    {ADSTERRA_CODE}
    <div class="article-body" style="line-height: 1.8;">
        {full_text_html}
        <p style="margin-top: 25px;">
            <a href="{html.escape(ref_link)}" target="_blank" rel="nofollow noopener" style="color: #0d6efd; text-decoration: none; font-weight: bold;">
                &rarr; Explore more references for {html.escape(kw.title())}
            </a>
        </p>
    </div>
    {ADSTERRA_CODE}
    """

    with DB_LOCK:
        conn = sqlite3.connect(DB_PATH, timeout=30)
        cursor = conn.cursor()
        try:
            cursor.execute(
                "INSERT INTO artikel (link, judul, konten, gambar, tanggal_publish, tanggal_update) VALUES (?, ?, ?, ?, ?, ?)",
                (synthetic_link, judul, konten_lengkap, image_url, now_iso, now_iso),
            )
            conn.commit()
            shared_links.add(synthetic_link)
            shared_titles.append(judul)
            return 1, 0
        except sqlite3.IntegrityError:
            return 0, 1
        except Exception:
            return 0, 0
        finally:
            conn.close()


def generate_articles_from_keywords():
    if not os.path.exists(KEYWORDS_FILE):
        print(f"[ERROR] File {KEYWORDS_FILE} tidak ditemukan!")
        return

    init_db()
    loaded = load_keywords(KEYWORDS_FILE)
    if isinstance(loaded, tuple) and len(loaded) == 2 and isinstance(loaded[1], int):
        (keywords_list, _), total_kw = loaded
    else:
        print("[ERROR] Gagal membaca daftar keyword.")
        return

    if not keywords_list:
        print("[!] keywords.txt kosong.")
        return

    shared_links = load_existing_links_set(DB_PATH)
    conn = sqlite3.connect(DB_PATH, timeout=30)
    cur = conn.cursor()
    cur.execute("SELECT judul FROM artikel ORDER BY id DESC LIMIT 2000")
    shared_titles = [r[0] for r in cur.fetchall()]
    conn.close()

    pending_keywords = [
        kw for kw in keywords_list
        if f"{BASE_URL}/keyword-topic/{re.sub(r'[^a-z0-9]+', '-', kw.lower()).strip('-') or 'topic'}" not in shared_links
    ]

    batch_keywords = pending_keywords[:KEYWORD_ARTICLES_PER_RUN]
    print(f"[*] Total Keyword di {KEYWORDS_FILE} : {total_kw}")
    print(f"[*] Keyword Belum Diproses       : {len(pending_keywords)}")
    print(f"[*] Batch Eksekusi Sekarang      : {len(batch_keywords)} keyword\n")

    total_baru = 0
    total_dup = 0

    with ThreadPoolExecutor(max_workers=6) as executor:
        futures = {
            executor.submit(process_single_keyword, kw, shared_links, shared_titles): kw
            for kw in batch_keywords
        }
        for idx, future in enumerate(as_completed(futures), start=1):
            kw = futures[future]
            try:
                b, d = future.result()
                total_baru += b
                total_dup += d
                if b > 0:
                    print(f"[{idx}/{len(batch_keywords)}] ✅ Artikel dibuat untuk keyword: '{kw}'")
            except Exception as err:
                print(f"[{idx}/{len(batch_keywords)}] ⚠️ Gagal '{kw}': {err}")

    print(f"\n[*] Selesai generate keyword: +{total_baru} artikel baru, {total_dup} dilewati/duplikat.")

    total_pages, single_article_urls, category_urls = export_paginated_files()
    generate_sitemap_and_robots(total_baru, total_dup, total_pages, single_article_urls, category_urls)

    conn = sqlite3.connect(DB_PATH, timeout=30)
    cur = conn.cursor()
    cur.execute("SELECT id, judul, konten, gambar, tanggal_publish, tanggal_update, link FROM artikel ORDER BY id DESC")
    all_rows = cur.fetchall()
    conn.close()

    generate_google_news_sitemap(all_rows, hours=48)
    generate_image_sitemap(all_rows)
    generate_html_sitemap_page(all_rows)
    hub_urls = build_pillar_topic_hubs(all_rows, min_articles=3, max_hubs=25)
    eeat_urls = generate_eeat_trust_pages()
    append_extra_urls_to_sitemap(hub_urls + eeat_urls)
    remove_noindex_urls_from_sitemap()
    sync_lastmod_dates_in_sitemap(all_rows)
    validate_sitemap_urls_limit()
    generate_llms_txt(all_rows)
    generate_sitemap_index(["sitemap.xml", "news-sitemap.xml", "image-sitemap.xml"])
    print(f"✅ Portal HTML & Sitemap diperbarui! Total artikel aktif: {len(all_rows)}")


if __name__ == "__main__":
    generate_articles_from_keywords()
