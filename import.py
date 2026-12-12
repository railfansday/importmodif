import os
import re
import html
import json
import math
import time
import sqlite3
import random
import importlib.util
import urllib.parse
from datetime import datetime
from bs4 import BeautifulSoup
from concurrent.futures import ThreadPoolExecutor, as_completed
import feedparser
import requests

# Memuat import.py secara dinamis karena 'import' adalah reserved keyword di Python
_spec = importlib.util.spec_from_file_location("portal_module", os.path.join(os.path.dirname(os.path.abspath(__file__)), "import.py"))
portal = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(portal)

KEYWORDS_FILE = "keywords.txt"
KEYWORD_ARTICLES_PER_RUN = int(os.environ.get("KEYWORD_ARTICLES_PER_RUN", "50"))
KEYWORD_LANG = os.environ.get("KEYWORD_LANG", "en").strip()  # 'en' atau 'id'
KEYWORD_COUNTRY = os.environ.get("KEYWORD_COUNTRY", "US").strip()  # 'US' atau 'ID'


def build_google_news_rss_for_keyword(keyword: str, hl: str = "en", gl: str = "US") -> str:
    """Membentuk URL Google News RSS khusus untuk mencari sumber fakta dari keyword tertentu."""
    encoded_kw = urllib.parse.quote_plus(keyword.strip())
    ceid = f"{gl}:{hl}"
    return f"https://news.google.com/rss/search?q={encoded_kw}&hl={hl}&gl={gl}&ceid={ceid}"


def fetch_source_snippets_for_keyword(keyword: str, max_items: int = 5) -> list[dict]:
    """Mengambil ringkasan berita/fakta terkini dari Google News RSS berdasarkan keyword."""
    rss_url = build_google_news_rss_for_keyword(keyword, hl=KEYWORD_LANG, gl=KEYWORD_COUNTRY)
    feed = portal.fetch_feed_safely(rss_url, timeout=12)
    if not feed or not getattr(feed, "entries", None):
        return []

    results = []
    for entry in feed.entries[:max_items]:
        title = portal.normalize_article_title(entry.get("title", ""))
        link = portal.strip_tracking_params(entry.get("link", ""))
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
    """
    Menyusun artikel panjang (>400 kata, >=6 paragraf) dari keyword + sumber berita terkait,
    agar lolos filter kualitas import.py (min_words=350, min_paragraphs=4) tanpa thin content.
    """
    kw_title = keyword.strip().title()
    now_str = datetime.now().strftime("%B %d, %Y")

    if sources:
        primary = sources[0]
        title = portal.normalize_article_title(
            f"{kw_title}: Key Insights, Recent Developments, and Complete Overview ({datetime.now().year})"
        )
        source_link = primary["link"] or f"https://news.google.com/search?q={urllib.parse.quote_plus(keyword)}"
    else:
        title = portal.normalize_article_title(
            f"Complete Guide to {kw_title}: Specifications, Benefits, and Practical Tips"
        )
        source_link = f"https://www.google.com/search?q={urllib.parse.quote_plus(keyword)}"

    paragraphs = []

    # Paragraf 1: Pembuka & konteks keyword
    paragraphs.append(
        f"<p>Understanding <strong>{html.escape(kw_title)}</strong> has become increasingly important for readers, "
        f"buyers, and enthusiasts looking for accurate, up-to-date information as of {now_str}. "
        f"Whether you are researching {html.escape(keyword.lower())} for daily use, comparing available options, "
        f"or tracking recent market developments, having a structured overview helps you make better decisions.</p>"
    )

    # Paragraf 2-4: Integrasi fakta dari sumber RSS jika tersedia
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

    # Paragraf 5: Panduan praktis / poin evaluasi
    paragraphs.append(f"<h2 style='margin-top:16px; margin-bottom:8px;'>What to Consider When Researching {html.escape(kw_title)}</h2>")
    paragraphs.append(
        f"<p>When evaluating topics or products connected to <strong>{html.escape(kw_title)}</strong>, start by checking "
        f"reliability, authentic specifications, and compatibility with your specific needs. Comparing trusted references "
        f"and checking recent updates ensures that the information you rely on remains relevant and actionable.</p>"
    )

    # Paragraf 6: Penutup
    paragraphs.append(
        f"<p>As interest in {html.escape(keyword.lower())} continues to evolve, staying informed through curated summaries "
        f"and verified updates remains the most effective approach. Bookmark this page or explore related topics in our "
        f"catalog for ongoing coverage around {html.escape(kw_title)}.</p>"
    )

    body_html = "\n".join(paragraphs)
    body_html = portal.sanitize_html_content(portal.local_paraphrase(body_html))
    return title, body_html, source_link


def process_single_keyword(keyword: str, shared_links: set, shared_titles: list) -> tuple[int, int]:
    """Memproses 1 keyword dari keywords.txt menjadi 1 artikel tersimpan di SQLite."""
    kw = keyword.strip()
    if not kw:
        return 0, 0

    # Buat link unik berbasis slug keyword agar tidak bentrok dengan UNIQUE constraint link di SQLite
    kw_slug = re.sub(r"[^a-z0-9]+", "-", kw.lower()).strip("-") or "topic"
    synthetic_link = f"{portal.BASE_URL}/keyword-topic/{kw_slug}"

    with portal.DB_LOCK:
        if synthetic_link in shared_links:
            return 0, 1

    sources = fetch_source_snippets_for_keyword(kw, max_items=5)
    judul, full_text_html, ref_link = compose_structured_article_from_keyword(kw, sources)

    with portal.DB_LOCK:
        if portal.is_duplicate_by_title_similarity(judul, shared_titles, threshold=0.88):
            return 0, 1

    if portal.is_thin_content(full_text_html, min_words=280):
        return 0, 0

    now_iso = datetime.now().isoformat()
    image_url = portal.DEFAULT_PLACEHOLDER_IMG

    konten_lengkap = f"""
    <div style="text-align:center; margin-bottom:20px;">
        <img src="{image_url}" alt="{html.escape(judul)}" style="max-width:100%; height:auto; border-radius:8px;" loading="lazy">
    </div>
    {portal.ADSTERRA_CODE}
    <div class="article-body" style="line-height: 1.8;">
        {full_text_html}
        <p style="margin-top: 25px;">
            <a href="{html.escape(ref_link)}" target="_blank" rel="nofollow noopener" style="color: #0d6efd; text-decoration: none; font-weight: bold;">
                &rarr; Explore more references for {html.escape(kw.title())}
            </a>
        </p>
    </div>
    {portal.ADSTERRA_CODE}
    """

    with portal.DB_LOCK:
        conn = sqlite3.connect(portal.DB_PATH, timeout=30)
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

    portal.init_db()
    loaded = portal.load_keywords(KEYWORDS_FILE)
    if isinstance(loaded, tuple) and len(loaded) == 2 and isinstance(loaded[1], int):
        (keywords_list, _), total_kw = loaded
    else:
        print("[ERROR] Gagal membaca daftar keyword.")
        return

    if not keywords_list:
        print("[!] keywords.txt kosong.")
        return

    shared_links = portal.load_existing_links_set(portal.DB_PATH)
    conn = sqlite3.connect(portal.DB_PATH, timeout=30)
    cur = conn.cursor()
    cur.execute("SELECT judul FROM artikel ORDER BY id DESC LIMIT 2000")
    shared_titles = [r[0] for r in cur.fetchall()]
    conn.close()

    # Pilih keyword yang belum pernah dibuat artikelnya
    pending_keywords = [
        kw for kw in keywords_list
        if f"{portal.BASE_URL}/keyword-topic/{re.sub(r'[^a-z0-9]+', '-', kw.lower()).strip('-') or 'topic'}" not in shared_links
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

    # Bangun ulang seluruh halaman HTML statis, kategori, sitemap, RSS, dan indeks SEO menggunakan fungsi import.py
    total_pages, single_article_urls, category_urls = portal.export_paginated_files()
    portal.generate_sitemap_and_robots(total_baru, total_dup, total_pages, single_article_urls, category_urls)

    conn = sqlite3.connect(portal.DB_PATH, timeout=30)
    cur = conn.cursor()
    cur.execute("SELECT id, judul, konten, gambar, tanggal_publish, tanggal_update, link FROM artikel ORDER BY id DESC")
    all_rows = cur.fetchall()
    conn.close()

    portal.generate_google_news_sitemap(all_rows, hours=48)
    portal.generate_image_sitemap(all_rows)
    portal.generate_html_sitemap_page(all_rows)
    hub_urls = portal.build_pillar_topic_hubs(all_rows, min_articles=3, max_hubs=25)
    eeat_urls = portal.generate_eeat_trust_pages()
    portal.append_extra_urls_to_sitemap(hub_urls + eeat_urls)
    portal.remove_noindex_urls_from_sitemap()
    portal.sync_lastmod_dates_in_sitemap(all_rows)
    portal.validate_sitemap_urls_limit()
    portal.generate_llms_txt(all_rows)
    portal.generate_sitemap_index(["sitemap.xml", "news-sitemap.xml", "image-sitemap.xml"])
    print(f"✅ Portal HTML & Sitemap diperbarui! Total artikel aktif: {len(all_rows)}")


if __name__ == "__main__":
    generate_articles_from_keywords()
