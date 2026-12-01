import argparse
import ast
import io
import json
import os
import shutil
import zlib
import re
import sys
import uuid
import time
import zipfile
import threading
import webbrowser
import subprocess
import socket
import ipaddress
import unicodedata
from difflib import SequenceMatcher
from pathlib import Path
from typing import Dict, List, Optional
from urllib.parse import urlparse, urljoin, quote, parse_qs
from concurrent.futures import ThreadPoolExecutor, as_completed

# Extrai a interface e os arquivos do PWA sem carregar dependências nem iniciar a API.
if "--export-html" in sys.argv[1:]:
    parser = argparse.ArgumentParser(description="Extrai a interface web e os arquivos do PWA do Syndra.")
    parser.add_argument(
        "--export-html",
        nargs="?",
        const=Path(__file__).resolve().parent / "index.html",
        type=Path,
        metavar="ARQUIVO",
        help="salva a página extraída (padrão: index.html ao lado de v3.py)",
    )
    args = parser.parse_args()
    source_path = Path(__file__).resolve()
    output_path = args.export_html
    if output_path.resolve() == source_path:
        raise SystemExit("O arquivo de saída não pode ser o próprio v3.py.")
    sidecar_names = {"service-worker.js", "manifest.webmanifest", "pwa-icon.svg"}
    if output_path.name.lower() in sidecar_names:
        raise SystemExit("O HTML não pode usar o mesmo nome de um arquivo auxiliar do PWA.")

    module = ast.parse(source_path.read_text(encoding="utf-8"), filename=str(source_path))
    export_values = {}
    required_values = {"HTML_PAGE", "PWA_SERVICE_WORKER", "PWA_ICON_SVG", "PWA_MANIFEST"}
    for node in module.body:
        if not isinstance(node, ast.Assign):
            continue
        names = {target.id for target in node.targets if isinstance(target, ast.Name)}
        for name in names.intersection(required_values):
            export_values[name] = ast.literal_eval(node.value)
    missing_values = required_values.difference(export_values)
    if missing_values:
        raise SystemExit(f"Não foi possível extrair os recursos do PWA: {', '.join(sorted(missing_values))}.")
    if not all(isinstance(export_values[name], str) for name in ("HTML_PAGE", "PWA_SERVICE_WORKER", "PWA_ICON_SVG")):
        raise SystemExit("Um ou mais recursos do PWA não são textos válidos.")
    if not isinstance(export_values["PWA_MANIFEST"], dict):
        raise SystemExit("O manifesto do PWA não é válido.")

    output_path.parent.mkdir(parents=True, exist_ok=True)
    output_path.write_text(export_values["HTML_PAGE"], encoding="utf-8")
    (output_path.parent / "service-worker.js").write_text(export_values["PWA_SERVICE_WORKER"], encoding="utf-8")
    (output_path.parent / "manifest.webmanifest").write_text(
        json.dumps(export_values["PWA_MANIFEST"], ensure_ascii=False, indent=2),
        encoding="utf-8",
    )
    (output_path.parent / "pwa-icon.svg").write_text(export_values["PWA_ICON_SVG"], encoding="utf-8")
    print(f"Página e arquivos do PWA extraídos para: {output_path.parent.resolve()}")
    raise SystemExit(0)

# =============================================================================
# 1. AUTO-INSTALAÇÃO DE DEPENDÊNCIAS
# =============================================================================
REQUIRED_PACKAGES = {
    "colorama": "colorama",
    "PIL": "pillow",
    "requests": "requests",
    "bs4": "beautifulsoup4",
    "fastapi": "fastapi",
    "uvicorn": "uvicorn",
    "pydantic": "pydantic",
    "qrcode": "qrcode",
}

for module_name, pip_name in REQUIRED_PACKAGES.items():
    try:
        __import__(module_name)
    except ImportError:
        print(f"[*] Instalando dependência necessária: {pip_name}...")
        subprocess.check_call([sys.executable, "-m", "pip", "install", pip_name])

import requests
import qrcode
import uvicorn
from PIL import Image
from bs4 import BeautifulSoup
from colorama import Fore, Style, init
from requests.adapters import HTTPAdapter
from urllib3.util.retry import Retry
from fastapi import FastAPI, HTTPException, Query, Request
from fastapi.middleware.cors import CORSMiddleware
from fastapi.responses import HTMLResponse, JSONResponse, Response, FileResponse
from pydantic import BaseModel
from qrcode.image.svg import SvgPathImage

try:
    from curl_cffi import requests as cffi_requests
except ImportError:
    try:
        print("[*] Instalando curl_cffi (melhora o acesso aos vídeos)...")
        subprocess.run([sys.executable, "-m", "pip", "install", "curl_cffi"], check=True)
        from curl_cffi import requests as cffi_requests
    except Exception:
        cffi_requests = None

init(autoreset=True)

# =============================================================================
# 2. CONFIGURAÇÕES E SESSÃO HTTP ROBUSTA
# =============================================================================
BASE_DIR = Path(__file__).resolve().parent
LEGACY_DOWNLOAD_DIR = BASE_DIR / "Downloads"
DOWNLOAD_DIR = BASE_DIR / "Syndra_Download"
if LEGACY_DOWNLOAD_DIR.is_dir() and not DOWNLOAD_DIR.exists():
    LEGACY_DOWNLOAD_DIR.rename(DOWNLOAD_DIR)
elif LEGACY_DOWNLOAD_DIR.is_dir() and DOWNLOAD_DIR.is_dir():
    print(Fore.YELLOW + f"Pasta antiga de downloads preservada em: {LEGACY_DOWNLOAD_DIR}")
DOWNLOAD_DIR.mkdir(parents=True, exist_ok=True)

def device_download_dir(device_id: str) -> Path:
    if device_id == "legacy":
        folder_name = "legacy"
    elif re.fullmatch(r"[a-f0-9]{32}", device_id or ""):
        folder_name = device_id
    else:
        raise HTTPException(status_code=400, detail="Identificador de dispositivo inválido.")
    root = DOWNLOAD_DIR / folder_name
    root.mkdir(parents=True, exist_ok=True)
    return root

HEADERS = {
    "User-Agent": (
        "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
        "AppleWebKit/537.36 (KHTML, like Gecko) Chrome/126.0.0.0 Safari/537.36"
    ),
    "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,image/avif,image/webp,*/*;q=0.8",
    "Accept-Language": "pt-BR,pt;q=0.9,en-US;q=0.8,en;q=0.7",
}

def criar_sessao() -> requests.Session:
    session = requests.Session()
    session.headers.update(HEADERS)
    retry = Retry(
        total=3,
        backoff_factor=0.5,
        status_forcelist=[429, 500, 502, 503, 504],
        allowed_methods=["GET", "POST"],
    )
    adapter = HTTPAdapter(max_retries=retry, pool_connections=20, pool_maxsize=20)
    session.mount("http://", adapter)
    session.mount("https://", adapter)
    return session

SESSION = criar_sessao()
PREVIEW_CACHE: Dict[str, dict] = {}
PREVIEW_LOCK = threading.Lock()

# =============================================================================
# 3. FUNÇÕES AUXILIARES
# =============================================================================
def limpar_nome_arquivo(nome: str) -> str:
    limpo = re.sub(r'[\\/*?:"<>|]', "", nome or "").strip()
    return limpo[:120] if limpo else "Manga_Sem_Titulo"

def normalizar_url_imagem(src: Optional[str], base_url: str) -> Optional[str]:
    if not src: return None
    s = src.strip()
    if not s or s.startswith("data:"): return None
    if "," in s and (" " in s or "w," in s or "x," in s):
        s = s.split(",")[-1].strip().split(" ")[0]
    if s.startswith("//"): return "https:" + s
    if not s.startswith("http"): return urljoin(base_url, s)
    return s

def extrair_img_tag(tag, base_url: str) -> Optional[str]:
    if not tag: return None
    for attr in ("data-src", "data-lazy-src", "data-original", "src", "data-srcset", "srcset"):
        val = tag.get(attr)
        url = normalizar_url_imagem(val, base_url)
        if url and not any(ign in url.lower() for ign in ("spinner", "loading", "placeholder.gif", "blank.gif")):
            return url
    return None

def extrair_bg_style(tag, base_url: str) -> Optional[str]:
    if not tag: return None
    style = tag.get("style", "")
    m = re.search(r'background-image\s*:\s*url\(["\']?([^"\')]+)["\']?\)', style, re.IGNORECASE)
    if m: return normalizar_url_imagem(m.group(1), base_url)
    return None

def extrair_numero_capitulo(texto: str, url: str) -> float:
    for alvo in (url, texto):
        m = re.search(r"(?:cap[íi]tulo|cap\.?|chapter)[^\d]*(\d+(?:[.,]\d+)?)", alvo, re.IGNORECASE)
        if m: return float(m.group(1).replace(",", "."))
    m_num = re.search(r"(\d+(?:\.\d+)?)", texto)
    return float(m_num.group(1)) if m_num else 0.0

# =============================================================================
# 4. SCRAPERS (MangaLivre + GoMangas)
# =============================================================================
def ml_pesquisar(termo: str) -> List[dict]:
    url = f"https://mangalivre.to/?s={quote(termo.strip())}&post_type=wp-manga"
    try:
        r = SESSION.get(url, timeout=15)
        if r.status_code != 200: return []
        soup = BeautifulSoup(r.text, "html.parser")
        resultados, vistos = [], set()
        cards = soup.select(".c-tabs-item__content, .page-item-detail") or [a.parent for a in soup.select(".post-title a")]
        for card in cards:
            a = card.select_one(".post-title h3 a, .post-title a, h3 a")
            if not a: continue
            href = a.get("href", "").strip()
            if not href.startswith("http"): href = urljoin("https://mangalivre.to", href)
            partes = [p for p in urlparse(href).path.strip("/").split("/") if p]
            if len(partes) != 2 or partes[0] != "manga": continue
            titulo = a.get_text(strip=True) or a.get("title", "").strip()
            if not titulo or len(titulo) < 2: continue
            if any(term in titulo.lower() for term in ["capitulo", "capítulo", "mais lidos", "populares", "início"]): continue
            link = href.rstrip("/") + "/"
            if link in vistos: continue
            vistos.add(link)
            img_tag = card.select_one(".tab-thumb img, .item-thumb img, img")
            capa = extrair_img_tag(img_tag, "https://mangalivre.to")
            generos = [g.get_text(strip=True) for g in card.select(".mg_genres .summary-content a")]
            status_el = card.select_one(".mg_status .summary-content")
            ano_el = card.select_one(".mg_release .summary-content")
            nota_el = card.select_one(".meta-item.rating .score, .total_votes")
            ult_cap_el = card.select_one(".meta-item.latest-chap .chapter a")
            resultados.append({
                "titulo": titulo, "url": link, "fonte": "MangaLivre", "capa": capa, "banner": capa,
                "generos": generos, "status": status_el.get_text(strip=True) if status_el else None,
                "ano": ano_el.get_text(strip=True) if ano_el else None, "nota": nota_el.get_text(strip=True) if nota_el else None,
                "ultimo_capitulo": ult_cap_el.get_text(strip=True) if ult_cap_el else None,
            })
        return resultados
    except Exception: return []

def limpar_sinopse_mangalivre(texto: str) -> str:
    marcadores = (
        "se voce esta procurando",
        "confiabilidade, paixao e dedicacao",
        "plataforma feita por fas",
        "mantido por uma equipe apaixonada",
        "compromisso e oferecer uma alternativa segura",
        "promovendo o respeito ao manga enquanto arte",
    )
    partes = re.split(r"\n\s*\n", texto)
    limpas = []
    for parte in partes:
        normalizada = unicodedata.normalize("NFKD", parte.casefold())
        normalizada = "".join(c for c in normalizada if not unicodedata.combining(c))
        normalizada = re.sub(r"\s+", " ", normalizada).strip()
        if normalizada and not any(marcador in normalizada for marcador in marcadores):
            limpas.append(parte.strip())
    return "\n\n".join(limpas)

def ml_detalhes(url_manga: str) -> dict:
    url_manga = url_manga.rstrip("/") + "/"
    r = SESSION.get(url_manga, timeout=15)
    r.raise_for_status()
    soup = BeautifulSoup(r.text, "html.parser")
    titulo_el = soup.select_one(".post-title h1, h1")
    titulo = titulo_el.get_text(strip=True) if titulo_el else url_manga.rstrip("/").split("/")[-1]
    for badge in soup.select(".post-title h1 span.manga-title-badges"):
        titulo = titulo.replace(badge.get_text(strip=True), "").strip()
    capa = extrair_img_tag(soup.select_one(".summary_image img"), url_manga)
    banner = None
    for sel in (".profile-manga", ".c-page__content", ".manga-banner", ".site-content .top-banner"):
        el = soup.select_one(sel)
        if el:
            banner = extrair_bg_style(el, url_manga) or extrair_img_tag(el.select_one("img"), url_manga)
            if banner: break
    if not banner:
        og_img = soup.select_one('meta[property="og:image"]')
        if og_img: banner = normalizar_url_imagem(og_img.get("content"), url_manga)
    banner = banner or capa
    sinopse_el = soup.select_one(".summary__content, .description-summary .summary__content")
    sinopse = ""
    if sinopse_el:
        sinopse = "\n\n".join([p.get_text(" ", strip=True) for p in sinopse_el.find_all("p") if p.get_text(strip=True)]) or sinopse_el.get_text(" ", strip=True)
    if not sinopse:
        meta_desc = soup.select_one('meta[name="description"]')
        sinopse = meta_desc.get("content", "").strip() if meta_desc else ""
    sinopse = limpar_sinopse_mangalivre(sinopse)
    infos, generos = {}, []
    for item in soup.select(".post-content_item"):
        h = item.select_one(".summary-heading")
        c = item.select_one(".summary-content")
        if not h or not c: continue
        chave, valor = h.get_text(" ", strip=True).rstrip(":").strip(), c.get_text(" ", strip=True)
        if any(k in chave.lower() for k in ("gênero", "genero", "genre")):
            generos.extend([a.get_text(strip=True) for a in c.find_all("a") if a.get_text(strip=True)] or [v.strip() for v in valor.split(",") if v.strip()])
        infos[chave] = valor
    nota_el = soup.select_one(".post-total-rating .score, #averagerate")
    if nota_el and nota_el.get_text(strip=True): infos["Nota"] = nota_el.get_text(strip=True)
    capitulos, vistos = [], set()
    try:
        r_ajax = SESSION.post(url_manga + "ajax/chapters/", headers={"Referer": url_manga, "X-Requested-With": "XMLHttpRequest"}, timeout=12)
        soup_caps = BeautifulSoup(r_ajax.text, "html.parser") if r_ajax.status_code == 200 and len(r_ajax.text) > 80 else soup
    except Exception: soup_caps = soup
    for a in soup_caps.select(".wp-manga-chapter a, a[href*='capitulo']"):
        h = a.get("href", "").strip()
        if not h or "capitulo" not in h.lower(): continue
        h_norm = urljoin(url_manga, h).rstrip("/") + "/"
        if h_norm in vistos: continue
        vistos.add(h_norm)
        nome = a.get_text(" ", strip=True) or h_norm.rstrip("/").split("/")[-1].replace("-", " ").title()
        capitulos.append({"nome": nome, "url": h_norm, "num": extrair_numero_capitulo(nome, h_norm)})
    capitulos.sort(key=lambda x: x["num"])
    return {"titulo": titulo, "url": url_manga, "fonte": "MangaLivre", "capa": capa, "banner": banner, "sinopse": sinopse, "generos": list(dict.fromkeys(generos)), "infos": infos, "capitulos": capitulos}

def ml_extrair_imagens(url_cap: str) -> List[str]:
    r = SESSION.get(url_cap, headers={"Referer": url_cap}, timeout=18)
    if r.status_code != 200: return []
    soup = BeautifulSoup(r.text, "html.parser")
    urls = [extrair_img_tag(img, url_cap) for img in soup.select(".wp-manga-chapter-img, .reading-content img")]
    urls = [u for u in urls if u]
    if not urls:
        brutas = re.findall(r'https?://[^\s\'<>]+/wp-content/uploads/WP-manga/data/[^\s\'<>]+\.(?:webp|jpg|jpeg|png|avif)', r.text, re.IGNORECASE)
        urls = list(dict.fromkeys([b.strip() for b in brutas]))
    return urls

def gm_pesquisar(termo: str) -> List[dict]:
    url = f"https://gomangas.com/busca?q={quote(termo.strip())}"
    try:
        r = SESSION.get(url, timeout=15)
        if r.status_code != 200: return []
        soup = BeautifulSoup(r.text, "html.parser")
        resultados, vistos = [], set()
        badges = {"mangá", "manga", "manhwa", "manhua", "webtoon", "novel", "one-shot", "oneshot", "colorido", "em andamento", "completo", "hiato", "início", "populares", "lançamentos", "entrar", "cadastrar", "capítulo", "ler", "ver mais"}
        for a in soup.find_all("a", href=True):
            href = a["href"].strip()
            if not any(p in href for p in ["/manga/", "/obra/", "/series/"]): continue
            url_c = urljoin("https://gomangas.com", href).rstrip("/")
            if url_c in vistos: continue
            container = a.find_parent(["article", "li", "div"]) or a
            img_tag = a.select_one("img") or container.select_one("img")
            cands = []
            for root in (a, container):
                for el in root.select("h1, h2, h3, h4, h5, .title, [class*=title], [class*=name], strong, p, span"):
                    t = el.get_text(" ", strip=True)
                    if t and len(t) >= 2 and t.lower() not in badges and not re.match(r"^(cap\.?\s*\d+|★?\s*\d+(\\.\\d+)?)$", t, re.I): cands.append(t)
            for l in a.get_text("\n", strip=True).splitlines():
                l = l.strip()
                if l and len(l) >= 2 and l.lower() not in badges: cands.append(l)
            if img_tag and img_tag.get("alt"):
                alt = img_tag.get("alt").strip()
                if alt and alt.lower() not in badges: cands.append(alt)
            texto = cands[0] if cands else url_c.split("/")[-1].replace("-", " ").title()
            vistos.add(url_c)
            capa = extrair_img_tag(img_tag, "https://gomangas.com")
            if capa and any(x in capa.lower() for x in ("logo", "avatar", "icon")): capa = None
            resultados.append({"titulo": texto, "url": url_c, "fonte": "GoMangas", "capa": capa, "banner": capa, "generos": [], "status": None, "ano": None, "nota": None, "ultimo_capitulo": None})
        return resultados
    except Exception: return []

def gm_detalhes(url_manga: str) -> dict:
    url_manga = url_manga.rstrip("/")
    slug_manga = url_manga.split("/")[-1]
    r = SESSION.get(url_manga, timeout=15)
    r.raise_for_status()
    soup = BeautifulSoup(r.text, "html.parser")
    h1 = soup.select_one("h1")
    titulo = h1.get_text(" ", strip=True) if h1 else slug_manga.replace("-", " ").title()
    capa, banner = None, None
    og_img = soup.select_one('meta[property="og:image"]')
    og_url = normalizar_url_imagem(og_img.get("content"), url_manga) if og_img else None
    for el in soup.select("[style*='background-image']"):
        bg = extrair_bg_style(el, url_manga)
        if bg and not any(x in bg.lower() for x in ("logo", "avatar", "icon")):
            banner = bg; break
    for img in soup.find_all("img"):
        src = extrair_img_tag(img, url_manga)
        if not src: continue
        low = src.lower()
        if any(x in low for x in ("logo", "avatar", "icon", "badge")): continue
        classes = " ".join(img.get("class", [])).lower()
        alt = (img.get("alt") or "").lower()
        if "banner" in classes or "banner" in low: banner = banner or src
        elif not capa and ("capa" in alt or "cover" in classes or "manga" in low or slug_manga[:6] in low): capa = src
        elif not capa: capa = src
    capa = capa or og_url or banner
    banner = banner or og_url or capa
    sinopse = ""
    for sel in (".sinopse", ".synopsis", ".description", "[class*=sinopse]"):
        el = soup.select_one(sel)
        if el and len(el.get_text(strip=True)) > 30: sinopse = el.get_text(" ", strip=True); break
    if not sinopse:
        candidatos_p = [p.get_text(" ", strip=True) for p in soup.find_all("p") if len(p.get_text(strip=True)) > 60 and "copyright" not in p.get_text().lower()]
        if candidatos_p: sinopse = max(candidatos_p, key=len)
    if not sinopse:
        meta_desc = soup.select_one('meta[name="description"]')
        sinopse = meta_desc.get("content", "").strip() if meta_desc else ""
    generos = [a.get_text(strip=True) for a in soup.select("a[href*='genero'], a[href*='genre'], a[href*='tag']") if a.get_text(strip=True) and len(a.get_text(strip=True)) < 30]
    infos = {}
    page_text = soup.get_text(" ", strip=True)
    for st in ("Em Andamento", "Em Lançamento", "Completo", "Finalizado", "Hiato"):
        if re.search(rf"\b{st}\b", page_text, re.IGNORECASE): infos["Status"] = st; break
    capitulos_dict = {}
    for a in soup.find_all("a", href=True):
        href = a["href"].strip()
        texto = a.get_text(" ", strip=True)
        if "iniciar leitura" in texto.lower(): continue
        if "/ler/" in href:
            url_c = urljoin("https://gomangas.com", href)
            m = re.search(r"capitulo-([0-9]+(?:\.[0-9]+)?)", href)
            num = float(m.group(1)) if m else extrair_numero_capitulo(texto, href)
            nome = texto if ("cap" in texto.lower()) else f"Capítulo {m.group(1) if m else num:g}"
            capitulos_dict[num] = {"nome": nome, "url": url_c, "num": num}
    match_total = re.search(r"de\s+([0-9]+)", r.text)
    max_cap = int(match_total.group(1)) if match_total else (int(max(capitulos_dict.keys())) if capitulos_dict else 0)
    if max_cap > 0:
        for n in range(1, max_cap + 1):
            nf = float(n)
            if nf not in capitulos_dict:
                capitulos_dict[nf] = {"nome": f"Capítulo {n}", "url": f"https://gomangas.com/ler/{slug_manga}-capitulo-{n}", "num": nf}
    return {"titulo": titulo, "url": url_manga, "fonte": "GoMangas", "capa": capa, "banner": banner, "sinopse": sinopse, "generos": list(dict.fromkeys(generos)), "infos": infos, "capitulos": sorted(capitulos_dict.values(), key=lambda x: x["num"])}

def gm_extrair_imagens(url_cap: str) -> List[str]:
    r = SESSION.get(url_cap, headers={"Referer": "https://gomangas.com/"}, timeout=18)
    if r.status_code != 200: return []
    soup = BeautifulSoup(r.text, "html.parser")
    urls = [extrair_img_tag(img, "https://gomangas.com") for img in soup.find_all("img")]
    urls = [s for s in urls if s and any(ext in s.lower() for ext in (".webp", ".jpg", ".jpeg", ".png", ".avif")) and not any(ign in s.lower() for ign in ("logo", "avatar", "icon", "banner"))]
    if not urls:
        brutas = re.findall(r'https?://[^\s\'<>]+/manga/[^\s\'<>]+\.(?:webp|jpg|jpeg|png|avif)', r.text, re.IGNORECASE)
        urls = list(dict.fromkeys([b.strip() for b in brutas]))
    return urls

# -----------------------------------------------------------------------------
# Descobrir (listagem de obras populares para a página Início)
# -----------------------------------------------------------------------------
GM_TIPOS = {"mangá", "manga", "manhwa", "manhua", "webtoon", "novel", "one-shot", "oneshot"}
GM_GENEROS = {
    "aventura", "acao", "boys-love", "comedia", "crime", "drama", "ecchi", "esportes",
    "fantasia", "ficcao-cientifica", "mahou-shoujo", "girls-love", "hentai", "historico",
    "isekai", "mecha", "misterio", "medico", "musica", "psicologico", "romance",
    "slice-of-life", "sobrenatural", "super-herois", "suspense", "terror", "tragedia",
}

def _gm_slug(href: str) -> Optional[str]:
    caminho = urlparse(urljoin("https://gomangas.com", (href or "").strip())).path
    partes = [p for p in caminho.strip("/").split("/") if p]
    return partes[1] if len(partes) == 2 and partes[0] == "manga" else None

def _gm_escopo(a):
    """Sobe na árvore enquanto o container ainda pertencer a UMA única obra."""
    escopo, no = a, a.parent
    for _ in range(3):
        if not no or no.name in ("body", "html", "main"): break
        slugs = {_gm_slug(x["href"]) for x in no.find_all("a", href=True)} - {None}
        if len(slugs) != 1: break
        escopo, no = no, no.parent
    return escopo

def gm_listar(order: str = "popular", page: int = 1, genre: Optional[str] = None) -> List[dict]:
    if genre:
        url = f"https://gomangas.com/mangas?genre={quote(genre)}"
    else:
        url = f"https://gomangas.com/mangas?order={quote(order)}"
    if page > 1: url += f"&page={page}"
    r = SESSION.get(url, timeout=15)
    if r.status_code != 200: return []
    soup = BeautifulSoup(r.text, "html.parser")
    itens: Dict[str, dict] = {}
    for a in soup.find_all("a", href=True):
        slug = _gm_slug(a["href"])
        if not slug: continue
        link = f"https://gomangas.com/manga/{slug}"
        it = itens.setdefault(link, {"titulo": None, "url": link, "fonte": "GoMangas", "capa": None, "banner": None, "tipo": None, "ultimo_capitulo": None, "novo": False})
        escopo = _gm_escopo(a)
        img = escopo.select_one("img")
        if img:
            if not it["capa"]:
                capa = extrair_img_tag(img, "https://gomangas.com")
                if capa and not any(x in capa.lower() for x in ("logo", "avatar", "icon")): it["capa"] = capa
            alt = re.sub(r"^capa\s+de\s+", "", (img.get("alt") or "").strip(), flags=re.I).strip()
            if alt and not it["titulo"]: it["titulo"] = alt
        linhas = [l.strip() for l in escopo.get_text("\n", strip=True).splitlines() if l.strip()]
        livres = []
        for l in linhas:
            low = l.lower()
            m = re.match(r"^cap(?:[íi]tulo)?\.?\s*(\d+(?:[.,]\d+)?)$", l, re.IGNORECASE)
            if low in GM_TIPOS:
                it["tipo"] = it["tipo"] or l
            elif low == "novo":
                it["novo"] = True
            elif m:
                it["ultimo_capitulo"] = it["ultimo_capitulo"] or f"Cap. {m.group(1)}"
            else:
                livres.append(l)
        if not it["titulo"] and livres: it["titulo"] = livres[0]
    resultado = []
    for link, it in itens.items():
        if not it["titulo"]: it["titulo"] = link.rstrip("/").split("/")[-1].replace("-", " ").title()
        it["banner"] = it["capa"]
        resultado.append(it)
    return resultado

def resumir_texto(texto: str, limite: int = 240) -> str:
    t = re.sub(r"\s+", " ", texto or "").strip()
    if len(t) <= limite: return t
    return t[:limite].rsplit(" ", 1)[0].rstrip(",.;:!? ") + "…"

# =============================================================================
# 5. GERENCIAMENTO DE DOWNLOADS & TAREFAS
# =============================================================================
TASKS: Dict[str, dict] = {}
TASKS_LOCK = threading.Lock()
DOWNLOAD_EXECUTOR = ThreadPoolExecutor(max_workers=2)
FREE_DOWNLOAD_CHAPTER_LIMIT = 5
PRO_DOWNLOAD_CHAPTER_LIMIT = 15
PRO_ACCESS_TOKENS = frozenset({
    "isl-2727",
    "SIC-4827",
    "LIS-1936",
    "CSI-7052",
    "ILS-8241",
    "SLC-3619",
    "CLI-5904",
    "ISC-2178",
    "LIC-6435",
    "SIL-9082",
    "CLS-1547",
})

def is_pro_access_token(token: Optional[str]) -> bool:
    return token in PRO_ACCESS_TOKENS

def atualizar_tarefa(task_id: str, **kwargs):
    with TASKS_LOCK:
        if task_id in TASKS:
            TASKS[task_id].update(kwargs)
            TASKS[task_id]["updated_at"] = time.time()

def gerar_pdf(arquivos_imagem: List[Path], caminho_pdf: Path) -> bool:
    if not arquivos_imagem: return False
    imagens_rgb = []
    try:
        for caminho in arquivos_imagem:
            with Image.open(caminho) as img:
                rgb = img.convert("RGB"); rgb.load(); imagens_rgb.append(rgb)
        if not imagens_rgb: return False
        imagens_rgb[0].save(caminho_pdf, save_all=True, append_images=imagens_rgb[1:], resolution=100.0)
        return True
    except Exception: return False
    finally:
        for im in imagens_rgb:
            try: im.close()
            except Exception: pass

def gerar_thumb_imagem(caminho_imagem: Path, caminho_thumb: Path) -> Optional[Path]:
    try:
        with Image.open(caminho_imagem) as imagem:
            thumb = imagem.convert("RGB")
            try:
                thumb.thumbnail((420, 630))
                caminho_thumb.parent.mkdir(parents=True, exist_ok=True)
                thumb.save(caminho_thumb, "JPEG", quality=82)
            finally:
                thumb.close()
        return caminho_thumb
    except Exception:
        return None

def gerar_zip(arquivos_imagem: List[Path], caminho_zip: Path) -> bool:
    if not arquivos_imagem: return False
    try:
        with zipfile.ZipFile(caminho_zip, "w", zipfile.ZIP_DEFLATED) as zf:
            for arq in arquivos_imagem: zf.write(arq, arcname=arq.name)
        return True
    except Exception: return False

def baixar_imagem_unica(idx: int, img_url: str, pasta_destino: Path, referer: str) -> Optional[Path]:
    ext = img_url.split(".")[-1].split("?")[0].lower()
    if ext not in ("webp", "jpg", "jpeg", "png", "avif"): ext = "webp"
    caminho_img = pasta_destino / f"pagina_{idx:03d}.{ext}"
    try:
        r = SESSION.get(img_url, headers={"User-Agent": HEADERS["User-Agent"], "Referer": referer, "Accept": "image/*"}, timeout=20)
        if r.status_code == 200 and r.content:
            caminho_img.write_bytes(r.content)
            return caminho_img
    except Exception: pass
    return None

def executar_tarefa_download(task_id: str, manga_titulo: str, fonte: str, capitulos: List[dict], formato: str, download_root: Path, nova_copia: bool = False):
    atualizar_tarefa(task_id, status="running", message="Iniciando downloads...")
    pasta_manga = limpar_nome_arquivo(manga_titulo)
    pasta_base = download_root / pasta_manga
    pasta_base.mkdir(parents=True, exist_ok=True)
    total_caps = len(capitulos)
    arquivos_gerados, erros = [], []

    for cap_idx, cap in enumerate(capitulos, start=1):
        url_cap = cap["url"]
        nome_cap_slug = limpar_nome_arquivo(url_cap.rstrip("/").split("/")[-1] or cap.get("nome", f"cap_{cap_idx}"))
        sufixo_copia = f"_copia_{uuid.uuid4().hex[:8]}" if nova_copia else ""
        atualizar_tarefa(task_id, current_chapter=cap.get("nome", nome_cap_slug), chapter_index=cap_idx, total_chapters=total_caps, page_index=0, total_pages=0, message=f"Extraindo páginas de {cap.get('nome', nome_cap_slug)} ({cap_idx}/{total_caps})...")
        urls_imagens = gm_extrair_imagens(url_cap) if (fonte == "GoMangas" or "gomangas.com" in url_cap) else ml_extrair_imagens(url_cap)
        if not urls_imagens:
            erros.append(f"{cap.get('nome', nome_cap_slug)}: nenhuma imagem."); continue
        pasta_cap = pasta_base / f"{nome_cap_slug}{sufixo_copia}"; pasta_cap.mkdir(parents=True, exist_ok=True)
        total_pags = len(urls_imagens)
        atualizar_tarefa(task_id, total_pages=total_pags, message=f"Baixando {total_pags} páginas...")
        baixadas_map, concluidas = {}, 0
        with ThreadPoolExecutor(max_workers=5) as pool:
            futuros = {pool.submit(baixar_imagem_unica, i, u, pasta_cap, "https://gomangas.com/" if fonte == "GoMangas" else url_cap): i for i, u in enumerate(urls_imagens, start=1)}
            for fut in as_completed(futuros):
                i = futuros[fut]; concluidas += 1
                res = fut.result()
                if res: baixadas_map[i] = res
                atualizar_tarefa(task_id, page_index=concluidas)
        arquivos_ordenados = [baixadas_map[i] for i in sorted(baixadas_map.keys())]
        if not arquivos_ordenados:
            erros.append(f"{cap.get('nome', nome_cap_slug)}: falha ao baixar."); continue
        if formato in ("pdf", "pdf_imagens"):
            caminho_pdf = pasta_base / f"{pasta_manga}_{nome_cap_slug}{sufixo_copia}.pdf"
            if gerar_pdf(arquivos_ordenados, caminho_pdf):
                arquivos_gerados.append({"name": caminho_pdf.name, "rel_path": caminho_pdf.relative_to(download_root).as_posix(), "type": "pdf"})
                pagina_capa = baixadas_map.get(2) or baixadas_map.get(1)
                if pagina_capa:
                    gerar_thumb_imagem(pagina_capa, pasta_base / ".thumbs" / f"{caminho_pdf.stem}.jpg")
                if formato == "pdf":
                    for img_p in arquivos_ordenados:
                        try: img_p.unlink()
                        except Exception: pass
                    try: pasta_cap.rmdir()
                    except Exception: pass
        elif formato == "zip":
            caminho_zip = pasta_base / f"{pasta_manga}_{nome_cap_slug}{sufixo_copia}.zip"
            if gerar_zip(arquivos_ordenados, caminho_zip):
                arquivos_gerados.append({"name": caminho_zip.name, "rel_path": caminho_zip.relative_to(download_root).as_posix(), "type": "zip"})
        else:
            arquivos_gerados.append({"name": f"{nome_cap_slug} ({len(arquivos_ordenados)} págs)", "rel_path": pasta_cap.relative_to(download_root).as_posix(), "type": "folder"})

    status_final = "completed" if arquivos_gerados and not erros else ("partial" if arquivos_gerados else "error")
    atualizar_tarefa(task_id, status=status_final, message="Concluído!" if status_final != "error" else "Falha no download", files=arquivos_gerados, errors=erros)

# =============================================================================
# 6. API FASTAPI (Com detecção automática de capa para a Biblioteca)
# =============================================================================
app = FastAPI(title="Manga-Livre Multi-Source API", version="3.0")
ALLOWED_CORS_ORIGINS = {
    "http://127.0.0.1:2236",
    "http://localhost:2236",
    "https://syra.cloud",
    "https://kfsa.store",
}
ALLOWED_CORS_ORIGINS.update(
    origin.strip().rstrip("/")
    for origin in os.environ.get("SYNDRA_CORS_ORIGINS", "").split(",")
    if origin.strip()
)
app.add_middleware(
    CORSMiddleware,
    allow_origins=sorted(ALLOWED_CORS_ORIGINS),
    allow_methods=["GET", "POST", "DELETE", "OPTIONS"],
    allow_headers=["Content-Type", "Cache-Control", "Range", "If-Range"],
    expose_headers=["X-Syndra-Offline", "Content-Disposition", "Accept-Ranges", "Content-Range"],
    max_age=600,
)

ERROR_PAGE_404 = r"""<!doctype html>
<html lang="pt-BR">
<head>
  <meta charset="utf-8" />
  <meta name="viewport" content="width=device-width, initial-scale=1, viewport-fit=cover" />
  <meta name="theme-color" content="#f5f7fb" />
  <title>404 · Syndra</title>
  <style>
    * { box-sizing: border-box; }
    body { min-height: 100vh; min-height: 100svh; margin: 0; padding: 24px; display: grid; place-items: center; color: #172033; background: radial-gradient(circle at 50% 20%, #e8efff 0, #f5f7fb 52%, #eef2f8 100%); font-family: Inter, ui-sans-serif, system-ui, -apple-system, "Segoe UI", sans-serif; }
    main { width: min(100%, 720px); padding: clamp(24px, 6vw, 52px); text-align: center; background: rgba(255,255,255,.82); border: 1px solid #e1e7f0; border-radius: 28px; box-shadow: 0 24px 70px rgba(31,48,80,.12); }
    .brand { margin: 0 0 18px; color: #23324c; font-size: 1.15rem; font-weight: 800; letter-spacing: -.06em; }
    svg { display: block; width: min(100%, 340px); height: auto; margin: 0 auto 8px; }
    .code { color: #5b6fe8; font-size: .75rem; font-weight: 800; letter-spacing: .18em; }
    h1 { margin: 8px 0; font-size: clamp(1.7rem, 5vw, 2.45rem); letter-spacing: -.045em; }
    p { max-width: 470px; margin: 0 auto; color: #66748b; line-height: 1.7; }
    .actions { display: flex; justify-content: center; flex-wrap: wrap; gap: 10px; margin-top: 26px; }
    a { min-height: 46px; padding: 12px 18px; display: inline-flex; align-items: center; justify-content: center; color: #fff; background: #4f62d8; border-radius: 12px; font-size: .92rem; font-weight: 700; text-decoration: none; transition: transform .18s, background .18s; }
    a:hover { transform: translateY(-2px); background: #3e50c4; }
    a.secondary { color: #34425a; background: #eef2f8; }
    a:focus-visible { outline: 3px solid #4f62d8; outline-offset: 3px; }
    @media (max-width: 480px) { body { padding: 12px; } main { border-radius: 20px; } .actions > a { flex: 1 1 100%; } }
    @media (prefers-reduced-motion: reduce) { *, *::before, *::after { transition-duration: .01ms !important; } }
  </style>
</head>
<body>
  <main>
    <div class="brand">Syndra</div>
    <svg viewBox="0 0 360 236" fill="none" xmlns="http://www.w3.org/2000/svg" aria-hidden="true">
      <defs><linearGradient id="book" x1="87" y1="70" x2="263" y2="202" gradientUnits="userSpaceOnUse"><stop stop-color="#8595FF"/><stop offset="1" stop-color="#6574DF"/></linearGradient><filter id="shadow" x="48" y="33" width="270" height="200" color-interpolation-filters="sRGB"><feGaussianBlur stdDeviation="10"/></filter></defs>
      <ellipse cx="180" cy="199" rx="112" ry="17" fill="#4355B5" fill-opacity=".12" filter="url(#shadow)"/>
      <circle cx="181" cy="112" r="88" fill="#E9EDFF"/>
      <path d="M92 76c26-10 53-6 79 11v91c-25-16-52-20-79-10V76Z" fill="url(#book)"/>
      <path d="M268 76c-26-10-53-6-79 11v91c25-16 52-20 79-10V76Z" fill="#fff" stroke="#CAD3F5" stroke-width="3"/>
      <path d="M112 98c16-4 31-1 44 7m-44 10c16-4 31-1 44 7m-44 10c13-3 25-2 36 3" stroke="#DDE3FF" stroke-width="5" stroke-linecap="round"/>
      <path d="M216 100h31m-31 13h28m-28 13h20" stroke="#C4CDEF" stroke-width="5" stroke-linecap="round"/>
      <circle cx="253" cy="63" r="31" fill="#F8FAFF" stroke="#6B7AE5" stroke-width="8"/>
      <path d="m275 86 23 23" stroke="#6B7AE5" stroke-width="11" stroke-linecap="round"/>
      <path d="M250 54v15m0 9v1" stroke="#6B7AE5" stroke-width="5" stroke-linecap="round"/>
      <path d="m79 52 5 10 11 2-8 8 2 11-10-5-10 5 2-11-8-8 11-2 5-10Zm210 69 3 6 7 1-5 5 1 7-6-3-6 3 1-7-5-5 7-1 3-6Z" fill="#F4B95F"/>
    </svg>
    <div class="code">ERRO 404</div>
    <h1>Esta página se perdeu entre capítulos.</h1>
    <p>O endereço pode estar incorreto ou o conteúdo foi movido. Você pode voltar ao Syndra e continuar de onde parou.</p>
    <div class="actions">
      <a href="/">Ir para o início</a>
      <a class="secondary" href="/" onclick="if (history.length > 1) { history.back(); return false; }">Voltar</a>
    </div>
  </main>
</body>
</html>"""

@app.exception_handler(404)
async def not_found_handler(request: Request, error: HTTPException):
    if request.url.path == "/api" or request.url.path.startswith("/api/") or "text/html" not in request.headers.get("accept", "").lower():
        return JSONResponse(status_code=404, content={"detail": error.detail})
    return HTMLResponse(content=ERROR_PAGE_404, status_code=404)

PWA_ICON_SVG = """<svg xmlns="http://www.w3.org/2000/svg" width="512" height="512" viewBox="0 0 512 512"><rect width="512" height="512" rx="112" fill="#fff"/><text x="256" y="390" text-anchor="middle" font-family="Arial,sans-serif" font-size="380" font-weight="800" fill="#000">S</text></svg>"""

PWA_MANIFEST = {
    "name": "Syndra",
    "short_name": "Syndra",
    "description": "Biblioteca e leitura de mangás",
    "start_url": "./",
    "scope": "./",
    "display": "standalone",
    "background_color": "#f8fafc",
    "theme_color": "#111827",
    "icons": [{"src": "./pwa-icon.svg", "sizes": "any", "type": "image/svg+xml", "purpose": "any"}],
}

PWA_SERVICE_WORKER = r"""
const SHELL_CACHE = "syndra-pwa-shell-v4";
const API_CACHE = "syndra-pwa-api-v1";
const FILE_CACHE = "syndra-pwa-files-v1";
const IMAGE_CACHE = "syndra-pwa-images-v1";
const CACHE_NAMES = [SHELL_CACHE, API_CACHE, FILE_CACHE, IMAGE_CACHE];
const ROOT_URL = new URL("./", self.location.href).href;
const IMAGE_PLACEHOLDER = `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 320 220"><rect width="320" height="220" rx="18" fill="#f1f5f9"/><rect x="95" y="46" width="130" height="98" rx="12" fill="#e2e8f0" stroke="#94a3b8" stroke-width="4"/><circle cx="185" cy="76" r="11" fill="#94a3b8"/><path d="m105 132 35-36 24 24 16-16 35 34" fill="none" stroke="#94a3b8" stroke-width="7" stroke-linecap="round" stroke-linejoin="round"/><text x="160" y="183" text-anchor="middle" fill="#64748b" font-family="system-ui,sans-serif" font-size="16" font-weight="600">Imagem indisponível</text></svg>`;

function imagePlaceholderResponse(offline = false) {
  const headers = {
    "Content-Type": "image/svg+xml; charset=utf-8",
    "Cache-Control": "no-store",
    "X-Syndra-Image-Fallback": "1"
  };
  if (offline) headers["X-Syndra-Offline"] = "1";
  return new Response(IMAGE_PLACEHOLDER, { status: 200, headers });
}

function offlineCopy(response) {
  const headers = new Headers(response.headers);
  headers.set("X-Syndra-Offline", "1");
  return new Response(response.body, { status: response.status, statusText: response.statusText, headers });
}

function offlineErrorResponse() {
  const html = `<!doctype html><html lang="pt-BR"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1,viewport-fit=cover"><meta name="theme-color" content="#f5f7fb"><title>Syndra indisponível</title><style>*{box-sizing:border-box}body{min-height:100vh;min-height:100svh;margin:0;padding:20px;display:grid;place-items:center;background:radial-gradient(circle at 50% 20%,#e8efff,#f5f7fb 58%,#eef2f8);color:#172033;font-family:system-ui,-apple-system,"Segoe UI",sans-serif}main{width:min(100%,520px);padding:clamp(22px,6vw,42px);text-align:center;background:#ffffffd9;border:1px solid #e1e7f0;border-radius:24px;box-shadow:0 20px 60px #1f30501c}.brand{font-weight:800;letter-spacing:-.06em}svg{display:block;width:min(100%,220px);height:auto;margin:18px auto}h1{font-size:clamp(1.35rem,5vw,1.8rem);letter-spacing:-.04em}p{color:#66748b;line-height:1.65}a{display:inline-flex;min-height:44px;margin-top:12px;padding:11px 18px;align-items:center;justify-content:center;border-radius:11px;background:#4f62d8;color:#fff;text-decoration:none;font-weight:700}@media(prefers-reduced-motion:reduce){*{scroll-behavior:auto!important;transition:none!important}}</style></head><body><main><div class="brand">Syndra</div><svg viewBox="0 0 160 140" fill="none" xmlns="http://www.w3.org/2000/svg" aria-hidden="true"><circle cx="80" cy="68" r="52" fill="#e9edff"/><path d="M47 61a47 47 0 0 1 66 0M59 73a30 30 0 0 1 42 0M72 85a12 12 0 0 1 16 0" stroke="#6677df" stroke-width="7" stroke-linecap="round"/><path d="m43 111 74-88" stroke="#e26d7a" stroke-width="9" stroke-linecap="round"/><circle cx="80" cy="68" r="62" stroke="#d4dcfa" stroke-width="2"/></svg><h1>Sem conexão</h1><p>O Syndra ainda não foi salvo offline neste dispositivo, ou este arquivo não está disponível aqui. Conecte-se e abra o app para preparar a Biblioteca.</p><a href="/">Tentar novamente</a></main></body></html>`;
  return new Response(html, {
    status: 503,
    headers: { "Content-Type": "text/html; charset=utf-8", "X-Syndra-Offline": "1" }
  });
}

async function networkFirst(request, cacheName) {
  const cache = await caches.open(cacheName);
  try {
    const response = await fetch(request);
    if (response.ok) await cache.put(request, response.clone());
    return response;
  } catch (_) {
    const cached = await cache.match(request);
    if (cached) return offlineCopy(cached);
    return new Response(JSON.stringify({ detail: "Este recurso ainda não foi salvo para uso offline." }), {
      status: 503,
      headers: { "Content-Type": "application/json; charset=utf-8", "X-Syndra-Offline": "1" }
    });
  }
}

async function rangeFromCache(request, response) {
  const range = request.headers.get("Range");
  if (!range) return response;
  const match = range.match(/^bytes=(\d*)-(\d*)$/);
  if (!match) return response;
  const data = await response.arrayBuffer();
  const total = data.byteLength;
  let start = match[1] ? Number(match[1]) : Math.max(0, total - Number(match[2]));
  let end = match[2] && match[1] ? Number(match[2]) : total - 1;
  if (!Number.isFinite(start) || !Number.isFinite(end) || start < 0 || start >= total || end < start) {
    return new Response(null, { status: 416, headers: { "Content-Range": `bytes */${total}` } });
  }
  end = Math.min(end, total - 1);
  const headers = new Headers(response.headers);
  headers.set("Accept-Ranges", "bytes");
  headers.set("Content-Range", `bytes ${start}-${end}/${total}`);
  headers.set("Content-Length", String(end - start + 1));
  headers.set("X-Syndra-Offline", "1");
  return new Response(data.slice(start, end + 1), { status: 206, statusText: "Partial Content", headers });
}

async function fileFirst(request) {
  const cache = await caches.open(FILE_CACHE);
  const key = new Request(request.url, { method: "GET" });
  const cached = await cache.match(key);
  if (cached) return rangeFromCache(request, offlineCopy(cached));
  try {
    const response = await fetch(request);
    if (response.ok && !request.headers.has("Range")) await cache.put(key, response.clone());
    return response;
  } catch (_) {
    return offlineErrorResponse();
  }
}

async function imageFirst(request) {
  const cache = await caches.open(IMAGE_CACHE);
  const cached = await cache.match(request);
  if (cached) return cached;
  try {
    const response = await fetch(request);
    if (!response.ok) return imagePlaceholderResponse();
    if (response.ok && response.headers.get("X-Syndra-Image-Fallback") !== "1") {
      try {
        await cache.put(request, response.clone());
      } catch (error) {
        console.warn("Não foi possível guardar a imagem no cache offline.", error);
      }
    }
    return response;
  } catch (_) {
    return imagePlaceholderResponse(true);
  }
}

self.addEventListener("install", event => {
  event.waitUntil((async () => {
    const cache = await caches.open(SHELL_CACHE);
    const response = await fetch(ROOT_URL, { cache: "reload" });
    if (!response.ok) throw new Error("Não foi possível salvar o app para uso offline.");
    await cache.put(ROOT_URL, response);
    await self.skipWaiting();
  })());
});

self.addEventListener("activate", event => {
  event.waitUntil((async () => {
    const keys = await caches.keys();
    await Promise.all(keys.filter(key => key.startsWith("syndra-pwa-") && !CACHE_NAMES.includes(key)).map(key => caches.delete(key)));
    await self.clients.claim();
  })());
});

self.addEventListener("fetch", event => {
  const request = event.request;
  if (request.method !== "GET") return;
  const url = new URL(request.url);
  if (url.origin !== self.location.origin) return;

  if (request.mode === "navigate") {
    event.respondWith((async () => {
      try {
        const response = await fetch(request);
        if (response.ok) {
          const cache = await caches.open(SHELL_CACHE);
          await cache.put(ROOT_URL, response.clone());
        }
        return response;
      } catch (_) {
        const cache = await caches.open(SHELL_CACHE);
        const cached = await cache.match(ROOT_URL);
        return cached ? offlineCopy(cached) : offlineErrorResponse();
      }
    })());
    return;
  }

  if (url.pathname === "/api/file") {
    event.respondWith(fileFirst(request));
  } else if (url.pathname === "/api/proxy-image") {
    event.respondWith(imageFirst(request));
  } else if (["/api/library", "/api/manga", "/api/offline-chapter-pages"].includes(url.pathname)) {
    event.respondWith(networkFirst(request, API_CACHE));
  }
});
"""

@app.get("/manifest.webmanifest")
def pwa_manifest():
    return Response(json.dumps(PWA_MANIFEST), media_type="application/manifest+json", headers={"Cache-Control": "no-cache"})

@app.get("/pwa-icon.svg")
def pwa_icon():
    return Response(PWA_ICON_SVG, media_type="image/svg+xml", headers={"Cache-Control": "public, max-age=31536000"})

@app.get("/service-worker.js")
def pwa_service_worker():
    return Response(
        PWA_SERVICE_WORKER,
        media_type="application/javascript",
        headers={"Cache-Control": "no-cache", "Service-Worker-Allowed": "/"},
    )

class ChapterItem(BaseModel):
    nome: str
    url: str

class DownloadRequest(BaseModel):
    manga_titulo: str = "Download_Direto"
    fonte: str = "MangaLivre"
    formato: str = "pdf"
    nova_copia: bool = False
    capitulos: List[ChapterItem]
    token: Optional[str] = None

class TokenValidationRequest(BaseModel):
    token: str

@app.get("/api/pix-qr.svg")
def api_pix_qr():
    qr = qrcode.QRCode(error_correction=qrcode.constants.ERROR_CORRECT_M, box_size=8, border=4)
    qr.add_data("Syradevops@gmail.com")
    qr.make(fit=True)
    image = qr.make_image(image_factory=SvgPathImage)
    output = io.BytesIO()
    image.save(output)
    return Response(content=output.getvalue(), media_type="image/svg+xml")

@app.post("/api/validate-token")
def api_validate_token(req: TokenValidationRequest):
    return {"valid": is_pro_access_token(req.token)}

@app.get("/api/health")
def api_health():
    return {"ok": True, "service": "syndra"}

@app.get("/api/search")
def api_search(q: str = Query(..., min_length=1), source: str = Query("all")):
    termo = q.strip()
    termo_normalizado = normalizar_termo_busca(termo)
    resultados = []
    if termo_normalizado:
        with ThreadPoolExecutor(max_workers=2) as pool:
            futures = []
            if source in ("all", "mangalivre"): futures.append(pool.submit(ml_pesquisar, termo))
            if source in ("all", "gomangas"): futures.append(pool.submit(gm_pesquisar, termo))
            for future in futures:
                try: resultados.extend(future.result())
                except Exception: pass
        resultados = [
            item for item in resultados
            if isinstance(item, dict)
            and termo_normalizado in normalizar_termo_busca(str(item.get("titulo") or ""))
        ]
    return {"query": termo, "total": len(resultados), "results": resultados}

@app.get("/api/manga")
def api_manga(url: str = Query(...), source: Optional[str] = Query(None)):
    try:
        fonte = source or ("GoMangas" if "gomangas.com" in url else "MangaLivre")
        return gm_detalhes(url) if fonte == "GoMangas" or "gomangas.com" in url else ml_detalhes(url)
    except Exception as e:
        raise HTTPException(status_code=500, detail=str(e))

@app.get("/api/chapter-preview")
def api_chapter_preview(url: str = Query(...), source: Optional[str] = Query(None)):
    with PREVIEW_LOCK:
        if url in PREVIEW_CACHE: return PREVIEW_CACHE[url]
    fonte = source or ("GoMangas" if "gomangas.com" in url else "MangaLivre")
    imgs = gm_extrair_imagens(url) if fonte == "GoMangas" or "gomangas.com" in url else ml_extrair_imagens(url)
    preview_img = imgs[1] if len(imgs) > 1 else (imgs[0] if imgs else None)
    res = {"first_page": preview_img, "total_pages": len(imgs), "pages": imgs}
    with PREVIEW_LOCK:
        if len(PREVIEW_CACHE) > 500: PREVIEW_CACHE.clear()
        PREVIEW_CACHE[url] = res
    return res

@app.get("/api/chapter-pages")
def api_chapter_pages(url: str = Query(...), source: Optional[str] = Query(None)):
    with PREVIEW_LOCK:
        hit = PREVIEW_CACHE.get(url)
        if hit and "pages" in hit: return {"pages": hit["pages"]}
    fonte = source or ("GoMangas" if "gomangas.com" in url else "MangaLivre")
    try:
        pages = gm_extrair_imagens(url) if fonte == "GoMangas" or "gomangas.com" in url else ml_extrair_imagens(url)
    except Exception as e:
        raise HTTPException(status_code=502, detail=str(e))
    if not pages: raise HTTPException(status_code=404, detail="Nenhuma página encontrada para este capítulo.")
    preview_img = pages[1] if len(pages) > 1 else pages[0]
    res = {"first_page": preview_img, "total_pages": len(pages), "pages": pages}
    with PREVIEW_LOCK:
        if len(PREVIEW_CACHE) > 500: PREVIEW_CACHE.clear()
        PREVIEW_CACHE[url] = res
    return {"pages": pages}

DISCOVER_CACHE: Dict[str, tuple] = {}
BRIEF_CACHE: Dict[str, dict] = {}
JIKAN_CACHE: Dict[str, tuple] = {}
JIKAN_CACHE_LOCK = threading.Lock()
JIKAN_REQUEST_LOCK = threading.Lock()
JIKAN_LAST_REQUEST_AT = 0.0
ANILIST_CACHE: Dict[str, tuple] = {}
ANILIST_CACHE_LOCK = threading.Lock()
ANILIST_GENRES_CACHE: Optional[tuple] = None
YOUTUBE_OPENING_CACHE: Dict[str, tuple] = {}
YOUTUBE_OPENING_LOCK = threading.Lock()

def solicitar_anilist(query: str, variables: Optional[dict] = None) -> dict:
    try:
        response = SESSION.post(
            "https://graphql.anilist.co",
            json={"query": query, "variables": variables or {}},
            headers={"Accept": "application/json", "Content-Type": "application/json"},
            timeout=20,
        )
        if response.status_code == 429:
            raise HTTPException(status_code=503, detail="O catálogo do AniList está temporariamente limitado.")
        response.raise_for_status()
        payload = response.json()
    except HTTPException:
        raise
    except (requests.RequestException, ValueError) as error:
        raise HTTPException(status_code=502, detail=f"Não foi possível consultar o AniList agora: {error}")
    if not isinstance(payload, dict):
        raise HTTPException(status_code=502, detail="A resposta do AniList veio em formato inválido.")
    if payload.get("errors"):
        first_error = payload["errors"][0] if isinstance(payload["errors"], list) and payload["errors"] else {}
        detail = first_error.get("message") if isinstance(first_error, dict) else None
        raise HTTPException(status_code=502, detail=detail or "O AniList retornou um erro.")
    return payload

def normalizar_titulo_jikan(value: str) -> str:
    normalized = unicodedata.normalize("NFKD", value or "")
    normalized = "".join(char for char in normalized if not unicodedata.combining(char))
    return re.sub(r"[^a-z0-9]+", " ", normalized.casefold()).strip()

def normalizar_termo_busca(value: str) -> str:
    normalized = unicodedata.normalize("NFKD", value or "")
    return "".join(
        char for char in normalized.casefold()
        if not unicodedata.combining(char) and char.isalnum()
    )

def solicitar_jikan(path: str, params: Optional[dict] = None) -> dict:
    global JIKAN_LAST_REQUEST_AT
    with JIKAN_REQUEST_LOCK:
        wait_seconds = 1.1 - (time.monotonic() - JIKAN_LAST_REQUEST_AT)
        if wait_seconds > 0:
            time.sleep(wait_seconds)
        JIKAN_LAST_REQUEST_AT = time.monotonic()
        try:
            response = SESSION.get(
                f"https://api.jikan.moe/v4/{path.lstrip('/')}",
                params=params,
                headers={"Accept": "application/json"},
                timeout=12,
            )
            if response.status_code == 429:
                raise HTTPException(status_code=503, detail="A busca de trailers está temporariamente limitada pelo MyAnimeList.")
            response.raise_for_status()
            payload = response.json()
        except HTTPException:
            raise
        except (requests.RequestException, ValueError) as error:
            raise HTTPException(status_code=502, detail=f"Não foi possível consultar o MyAnimeList agora: {error}")
    if not isinstance(payload, dict):
        raise HTTPException(status_code=502, detail="A resposta do MyAnimeList veio em formato inválido.")
    return payload

def titulos_jikan(anime: dict) -> List[str]:
    titles = [
        anime.get("title"),
        anime.get("title_english"),
        anime.get("title_japanese"),
    ]
    synonyms = anime.get("title_synonyms")
    if isinstance(synonyms, list):
        titles.extend(synonyms)
    alternate_titles = anime.get("titles")
    if isinstance(alternate_titles, list):
        titles.extend(
            entry.get("title")
            for entry in alternate_titles
            if isinstance(entry, dict)
        )
    return [title.strip() for title in titles if isinstance(title, str) and title.strip()]

def youtube_id_jikan(trailer: object) -> str:
    if not isinstance(trailer, dict):
        return ""
    youtube_id = str(trailer.get("youtube_id") or "").strip()
    if re.fullmatch(r"[A-Za-z0-9_-]{11}", youtube_id):
        return youtube_id
    for candidate in (trailer.get("embed_url"), trailer.get("url")):
        if not isinstance(candidate, str):
            continue
        parts = urlparse(candidate)
        hostname = (parts.hostname or "").lower()
        if hostname in ("youtube.com", "www.youtube.com", "www.youtube-nocookie.com"):
            match = re.fullmatch(r"/embed/([A-Za-z0-9_-]{11})/?", parts.path)
            if match:
                return match.group(1)
            if parts.path == "/watch":
                query_id = parse_qs(parts.query).get("v", [""])[0]
                if re.fullmatch(r"[A-Za-z0-9_-]{11}", query_id):
                    return query_id
        elif hostname == "youtu.be":
            short_id = parts.path.strip("/")
            if re.fullmatch(r"[A-Za-z0-9_-]{11}", short_id):
                return short_id
    return ""

def buscar_adaptacao_jikan(titulo: str) -> Optional[dict]:
    query = titulo.strip()[:180]
    normalized_query = normalizar_titulo_jikan(query)
    if not normalized_query:
        return None
    cache_key = normalized_query
    with JIKAN_CACHE_LOCK:
        cached = JIKAN_CACHE.get(cache_key)
        cache_ttl = 1800 if cached and cached[1] else 120
        if cached and time.time() - cached[0] < cache_ttl:
            return cached[1]

    payload = solicitar_jikan("anime", {"q": query, "limit": 25, "order_by": "members", "sort": "desc"})
    results = payload.get("data")
    if not isinstance(results, list):
        raise HTTPException(status_code=502, detail="A resposta da busca de animes veio em formato inválido.")

    best_match = None
    best_score = 0.0
    for anime in results:
        if not isinstance(anime, dict):
            continue
        normalized_titles = [normalizar_titulo_jikan(name) for name in titulos_jikan(anime)]
        normalized_titles = [name for name in normalized_titles if name]
        if not normalized_titles:
            continue
        score = max(
            1.0 if normalized_query == candidate else SequenceMatcher(None, normalized_query, candidate).ratio()
            for candidate in normalized_titles
        )
        if score > best_score:
            best_match, best_score = anime, score

    matched_anime = None
    if best_match and best_score >= 0.75:
        mal_id = best_match.get("mal_id")
        anime_title = best_match.get("title_english") or best_match.get("title")
        if isinstance(mal_id, int) and mal_id > 0 and isinstance(anime_title, str) and anime_title.strip():
            trailer = best_match.get("trailer")
            video_id = youtube_id_jikan(trailer)
            if not video_id:
                try:
                    detail = solicitar_jikan(f"anime/{mal_id}/full").get("data")
                    if isinstance(detail, dict):
                        video_id = youtube_id_jikan(detail.get("trailer"))
                except HTTPException:
                    pass
            matched_anime = {
                "title": anime_title.strip(),
                "url": f"https://myanimelist.net/anime/{mal_id}",
                "embed_url": f"https://www.youtube.com/embed/{video_id}?rel=0&playsinline=1" if video_id else None,
            }

    with JIKAN_CACHE_LOCK:
        if len(JIKAN_CACHE) > 500:
            JIKAN_CACHE.clear()
        JIKAN_CACHE[cache_key] = (time.time(), matched_anime)
    return matched_anime

def titulo_indica_opening(anime_title: str, video_title: str) -> bool:
    normalized_anime = normalizar_titulo_jikan(anime_title)
    normalized_video = normalizar_titulo_jikan(video_title)
    has_anime_title = bool(
        normalized_anime
        and normalized_anime.replace(" ", "") in normalized_video.replace(" ", "")
    )
    has_opening_marker = bool(re.search(
        r"\b(?:openings?|abertura|op\s*[-.#]?\s*\d+)\b",
        video_title,
        re.IGNORECASE,
    ))
    return has_anime_title and has_opening_marker

def youtube_initial_data(html: str) -> Optional[dict]:
    match = re.search(
        r"(?:var\s+)?ytInitialData\s*=\s*|window\[['\"]ytInitialData['\"]\]\s*=\s*|['\"]ytInitialData['\"]\s*:\s*",
        html,
    )
    if not match:
        return None
    try:
        payload, _ = json.JSONDecoder().raw_decode(html[match.end():])
    except (ValueError, json.JSONDecodeError):
        return None
    return payload if isinstance(payload, dict) else None

def buscar_opening_youtube(titulo: str) -> Optional[dict]:
    query_title = titulo.strip()[:160]
    normalized_query = normalizar_titulo_jikan(query_title)
    if not normalized_query:
        return None
    with YOUTUBE_OPENING_LOCK:
        cached = YOUTUBE_OPENING_CACHE.get(normalized_query)
        if cached and time.time() - cached[0] < (21600 if cached[1] else 600):
            return cached[1]
        try:
            response = SESSION.get(
                "https://www.youtube.com/results",
                params={"search_query": f"{query_title} opening"},
                headers={"Accept": "text/html"},
                timeout=15,
            )
            if response.status_code == 429:
                raise HTTPException(status_code=503, detail="A busca de openings no YouTube está temporariamente limitada.")
            response.raise_for_status()
        except HTTPException:
            raise
        except requests.RequestException as error:
            raise HTTPException(status_code=502, detail=f"Não foi possível pesquisar openings no YouTube agora: {error}")

        payload = youtube_initial_data(response.text)
        results = []
        seen_video_ids = set()
        if payload:
            pending = [payload]
            while pending:
                node = pending.pop()
                if isinstance(node, dict):
                    video = node.get("videoRenderer")
                    if isinstance(video, dict):
                        video_id = video.get("videoId")
                        title_data = video.get("title") or {}
                        if isinstance(title_data, dict):
                            runs = title_data.get("runs")
                            if not isinstance(runs, list):
                                runs = []
                            simple_title = title_data.get("simpleText")
                            video_title = simple_title if isinstance(simple_title, str) else " ".join(
                                part["text"]
                                for part in runs
                                if isinstance(part, dict) and isinstance(part.get("text"), str)
                            )
                        else:
                            video_title = ""
                        if (
                            isinstance(video_id, str)
                            and re.fullmatch(r"[A-Za-z0-9_-]{11}", video_id)
                            and isinstance(video_title, str)
                            and titulo_indica_opening(query_title, video_title)
                            and video_id not in seen_video_ids
                        ):
                            seen_video_ids.add(video_id)
                            results.append({
                                "video_id": video_id,
                                "video_title": video_title.strip(),
                                "video_url": f"https://www.youtube.com/watch?v={video_id}",
                                "embed_url": f"https://www.youtube.com/embed/{video_id}?rel=0&playsinline=1",
                            })
                            if len(results) >= 5:
                                break
                    pending.extend(reversed(list(node.values())))
                elif isinstance(node, list):
                    pending.extend(reversed(node))

        if len(results) < 5:
            renderer_matches = list(re.finditer(r'"videoRenderer"\s*:\s*\{', response.text))
            for index, renderer_match in enumerate(renderer_matches):
                start = renderer_match.end()
                end = renderer_matches[index + 1].start() if index + 1 < len(renderer_matches) else min(len(response.text), start + 12000)
                renderer_text = response.text[start:end]
                video_id_match = re.search(r'"videoId"\s*:\s*"([A-Za-z0-9_-]{11})"', renderer_text)
                title_match = re.search(
                    r'"title"\s*:\s*\{\s*"runs"\s*:\s*\[\s*\{\s*"text"\s*:\s*"((?:\\.|[^"\\])*)"',
                    renderer_text,
                )
                if not title_match:
                    title_match = re.search(
                        r'"title"\s*:\s*\{\s*"simpleText"\s*:\s*"((?:\\.|[^"\\])*)"',
                        renderer_text,
                    )
                if not video_id_match or not title_match:
                    continue
                try:
                    video_title = json.loads(f'"{title_match.group(1)}"')
                except ValueError:
                    continue
                video_id = video_id_match.group(1)
                if video_id not in seen_video_ids and titulo_indica_opening(query_title, video_title):
                    seen_video_ids.add(video_id)
                    results.append({
                        "video_id": video_id,
                        "video_title": video_title.strip(),
                        "video_url": f"https://www.youtube.com/watch?v={video_id}",
                        "embed_url": f"https://www.youtube.com/embed/{video_id}?rel=0&playsinline=1",
                    })
                    if len(results) >= 5:
                        break

        result = {**results[0], "openings": results} if results else None
        if len(YOUTUBE_OPENING_CACHE) > 500:
            YOUTUBE_OPENING_CACHE.clear()
        YOUTUBE_OPENING_CACHE[normalized_query] = (time.time(), result)
        return result

@app.get("/api/anime-adaptation")
def api_anime_adaptation(title: str = Query(..., min_length=1, max_length=180)):
    opening = None
    youtube_error = None
    try:
        opening = buscar_opening_youtube(title)
    except HTTPException as error:
        youtube_error = error
    if opening:
        return {
            "anime": {
                "title": title.strip(),
                "url": None,
                "video_source": "youtube",
                **opening,
            }
        }
    try:
        anime = buscar_adaptacao_jikan(title)
    except HTTPException:
        if youtube_error:
            raise youtube_error
        raise
    if anime is None and youtube_error:
        raise youtube_error
    return {"anime": anime}

# -----------------------------------------------------------------------------
# Player nativo: extrai o stream HLS do MegaPlay e serve via proxy (sem iframe/anúncios)
# -----------------------------------------------------------------------------
MEGAPLAY_BASE = "https://megaplay.buzz"
STREAM_CACHE: Dict[str, tuple] = {}
STREAM_CACHE_LOCK = threading.Lock()

def host_publico(url: str) -> bool:
    """Evita que o proxy seja usado para acessar rede local (SSRF)."""
    parts = urlparse(url)
    if parts.scheme not in ("http", "https") or not parts.hostname:
        return False
    try:
        infos = socket.getaddrinfo(parts.hostname, None)
    except OSError:
        return False
    for info in infos:
        ip = ipaddress.ip_address(info[4][0])
        if ip.is_private or ip.is_loopback or ip.is_link_local or ip.is_reserved or ip.is_multicast or ip.is_unspecified:
            return False
    return True

def extrair_stream_megaplay(anilist_id: int, episodio: int, audio: str) -> dict:
    page_url = f"{MEGAPLAY_BASE}/stream/ani/{anilist_id}/{episodio}/{audio}"
    try:
        page = SESSION.get(page_url, headers={"Referer": MEGAPLAY_BASE + "/"}, timeout=15)
    except requests.RequestException as error:
        raise HTTPException(status_code=502, detail=f"Não foi possível abrir a página do player: {error}")
    if page.status_code != 200:
        raise HTTPException(status_code=404 if page.status_code in (404, 410) else 502,
                            detail=f"O player respondeu HTTP {page.status_code} para este episódio.")
    match = re.search(r'data-id=["\']([^"\']+)["\']', page.text)
    if not match:
        raise HTTPException(status_code=502, detail="Não encontrei o identificador do vídeo na página do player.")
    try:
        resp = SESSION.get(
            f"{MEGAPLAY_BASE}/stream/getSources",
            params={"id": match.group(1)},
            headers={"Referer": page_url, "X-Requested-With": "XMLHttpRequest", "Accept": "application/json"},
            timeout=15,
        )
        data = resp.json()
    except (requests.RequestException, ValueError) as error:
        raise HTTPException(status_code=502, detail=f"Falha ao obter as fontes do vídeo: {error}")
    sources = data.get("sources") if isinstance(data, dict) else None
    if isinstance(sources, list) and sources:
        sources = sources[0]
    m3u8 = sources.get("file") if isinstance(sources, dict) else None
    if not isinstance(m3u8, str) or not m3u8.startswith("http"):
        raise HTTPException(status_code=502, detail="O player não devolveu um stream HLS (.m3u8) utilizável.")
    tracks = []
    for track in data.get("tracks") or []:
        if not isinstance(track, dict) or track.get("kind") not in ("captions", "subtitles"):
            continue
        file_url = track.get("file")
        if isinstance(file_url, str) and file_url.startswith("http"):
            tracks.append({"file": file_url, "label": str(track.get("label") or "Legenda"), "default": bool(track.get("default"))})
    return {"m3u8": m3u8, "referer": page_url, "tracks": tracks}

@app.get("/api/anime-stream")
def api_anime_stream(
    anilist_id: int = Query(..., ge=1),
    episode: int = Query(..., ge=1),
    audio: str = Query("sub"),
):
    audio = "dub" if audio == "dub" else "sub"
    key = f"{anilist_id}:{episode}:{audio}"
    with STREAM_CACHE_LOCK:
        hit = STREAM_CACHE.get(key)
        if hit and time.time() - hit[0] < 600:
            return hit[1]
    result = extrair_stream_megaplay(anilist_id, episode, audio)
    with STREAM_CACHE_LOCK:
        if len(STREAM_CACHE) > 200:
            STREAM_CACHE.clear()
        STREAM_CACHE[key] = (time.time(), result)
    return result

def _hls_proxy_url(kind: str, target: str, referer: str) -> str:
    return f"/api/hls/{kind}?url={quote(target, safe='')}&referer={quote(referer, safe='')}"

def cdn_request(method: str, url: str, referer: str, data=None, extra: Optional[dict] = None, timeout: int = 20):
    """Requisição às CDNs de vídeo: tenta imitar o Chrome e varia Referer/Origin até obter sucesso."""
    parts = urlparse(referer or url)
    origem = f"{parts.scheme}://{parts.netloc}"
    base = {"Referer": origem + "/", "Origin": origem, "Accept": "*/*", "Accept-Language": HEADERS["Accept-Language"]}
    if extra:
        base.update(extra)
    sem_origin = {k: v for k, v in base.items() if k != "Origin"}
    sem_ref = {k: v for k, v in base.items() if k not in ("Referer", "Origin")}
    estrategias = []
    if cffi_requests is not None:
        estrategias += [("chrome+origin", "cffi", base), ("chrome sem origin", "cffi", sem_origin), ("chrome sem referer", "cffi", sem_ref)]
    estrategias += [("requests+origin", "req", base), ("requests sem referer", "req", sem_ref)]
    ultimo, log = None, []
    for nome, motor, headers in estrategias:
        try:
            if motor == "cffi":
                r = cffi_requests.request(method, url, headers=headers, data=data, impersonate="chrome", timeout=timeout)
            else:
                r = SESSION.request(method, url, headers=headers, data=data, timeout=timeout)
        except Exception as error:
            log.append(f"{nome}: erro {str(error)[:60]}")
            continue
        log.append(f"{nome}: HTTP {r.status_code}")
        ultimo = r
        if r.status_code < 400:
            break
    if ultimo is None:
        raise HTTPException(status_code=502, detail="Não foi possível contatar a CDN: " + "; ".join(log))
    if ultimo.status_code >= 400:
        print(Fore.YELLOW + f"[proxy] {url[:100]} -> " + " | ".join(log))
    return ultimo

@app.get("/api/hls/manifest")
def api_hls_manifest(url: str = Query(...), referer: str = Query("")):
    if not host_publico(url):
        raise HTTPException(status_code=400, detail="Endereço não permitido.")
    ref = referer or url
    r = cdn_request("GET", url, ref, timeout=15)
    if r.status_code != 200:
        raise HTTPException(status_code=r.status_code, detail=f"A CDN respondeu HTTP {r.status_code} ao manifesto.")
    saida = []
    for linha in r.text.splitlines():
        l = linha.strip()
        if not l:
            continue
        if l.startswith("#"):
            def troca(m):
                alvo = urljoin(url, m.group(1))
                kind = "manifest" if ".m3u8" in alvo.lower().split("?")[0] else "segment"
                return f'URI="{_hls_proxy_url(kind, alvo, ref)}"'
            saida.append(re.sub(r'URI="([^"]+)"', troca, l))
        else:
            alvo = urljoin(url, l)
            kind = "manifest" if ".m3u8" in alvo.lower().split("?")[0] else "segment"
            saida.append(_hls_proxy_url(kind, alvo, ref))
    return Response(content="\n".join(saida) + "\n", media_type="application/vnd.apple.mpegurl", headers={"Cache-Control": "no-cache"})

@app.get("/api/hls/segment")
def api_hls_segment(url: str = Query(...), referer: str = Query("")):
    if not host_publico(url):
        raise HTTPException(status_code=400, detail="Endereço não permitido.")
    r = cdn_request("GET", url, referer or url, timeout=25)
    if r.status_code != 200:
        raise HTTPException(status_code=r.status_code, detail=f"A CDN respondeu HTTP {r.status_code} ao trecho.")
    return Response(content=r.content, media_type=(r.headers.get("Content-Type") or "video/MP2T").split(";")[0].strip())

# -----------------------------------------------------------------------------
# Embed "limpo": serve a página do player pelo nosso servidor, com proteção anti pop-up
# injetada. O iframe fica SEM atributo sandbox (o player detecta e recusa tocar).
# -----------------------------------------------------------------------------
EMBED_HOSTS = {"megaplay.buzz", "www.megaplay.buzz"}

AD_HOSTS = (
    "luugy.com", "rtmark.net", "doubleclick.net", "googlesyndication.com", "googleadservices.com",
    "popads.net", "popcash.net", "propellerads.com", "adsterra.com", "onclickads.net", "clickadu.com",
    "exoclick.com", "juicyads.com", "trafficjunky.com", "hilltopads.net", "monetag.com", "profitablecpmrate.com",
    "highperformanceformat.com", "effectivegatecpm.com", "adcash.com", "revenuecpmgate.com",
)

def host_de_anuncio(url: str) -> bool:
    host = (urlparse(url).hostname or "").lower()
    return any(host == d or host.endswith("." + d) for d in AD_HOSTS)

EMBED_GUARD_JS = r"""
(function () {
  var PAGE = __PAGE__;
  var ADS = __ADS__;
  var ORIGIN = location.origin;
  var enc = encodeURIComponent;
  function isAd(u) {
    try {
      var h = new URL(u, document.baseURI).hostname.toLowerCase();
      return ADS.some(function (d) { return h === d || h.endsWith("." + d); });
    } catch (e) { return false; }
  }
  // URLs absolutas no NOSSO servidor (o <base> aponta para o MegaPlay, então caminhos relativos quebrariam)
  function route(u) {
    try {
      var a = new URL(u, document.baseURI);
      if (a.origin === ORIGIN || !/^https?:$/.test(a.protocol)) return u;
      if (/\.m3u8$/i.test(a.pathname)) return ORIGIN + "/api/hls/manifest?url=" + enc(a.href) + "&referer=" + enc(PAGE);
      return ORIGIN + "/api/embed/raw?url=" + enc(a.href) + "&referer=" + enc(PAGE);
    } catch (e) { return u; }
  }
  var nativeFetch = window.fetch;
  window.fetch = function (input, init) {
    var raw = typeof input === "string" ? input : (input instanceof URL ? input.href : null);
    if (raw !== null) {
      if (isAd(raw)) return Promise.resolve(new Response("", { status: 204 }));
      return nativeFetch.call(this, route(raw), init);
    }
    return nativeFetch.call(this, input, init);
  };
  var nativeOpen = XMLHttpRequest.prototype.open;
  XMLHttpRequest.prototype.open = function (method, url) {
    var args = Array.prototype.slice.call(arguments);
    args[1] = isAd(String(url)) ? ORIGIN + "/api/embed/raw?url=" + enc("about:blank") : route(String(url));
    return nativeOpen.apply(this, args);
  };
  // Não deixa scripts/iframes de anúncio entrarem na página
  function blocked(node) {
    if (!node || !node.tagName) return false;
    var t = node.tagName.toUpperCase();
    return (t === "SCRIPT" || t === "IFRAME") && node.src && isAd(node.src);
  }
  var nAppend = Node.prototype.appendChild, nInsert = Node.prototype.insertBefore;
  Node.prototype.appendChild = function (n) { return blocked(n) ? n : nAppend.call(this, n); };
  Node.prototype.insertBefore = function (n, r) { return blocked(n) ? n : nInsert.call(this, n, r); };
  // Anti pop-up
  var fake = { closed: true, close: function () {}, focus: function () {}, blur: function () {}, postMessage: function () {}, location: {}, document: { write: function () {}, close: function () {} } };
  try { Object.defineProperty(window, "open", { value: function () { return fake; }, writable: false, configurable: false }); } catch (e) { window.open = function () { return fake; }; }
  document.addEventListener("click", function (e) {
    var a = e.target && e.target.closest ? e.target.closest("a[href]") : null;
    if (a && ((a.target && a.target !== "_self" && a.target !== "_parent" && a.target !== "_top") || isAd(a.href))) { e.preventDefault(); }
  }, true);
  var nAnchorClick = HTMLAnchorElement.prototype.click;
  HTMLAnchorElement.prototype.click = function () {
    if ((this.target && this.target !== "_self") || isAd(this.href)) return;
    return nAnchorClick.apply(this, arguments);
  };
  var nSubmit = HTMLFormElement.prototype.submit;
  HTMLFormElement.prototype.submit = function () {
    if (this.target && this.target !== "_self") return;
    return nSubmit.apply(this, arguments);
  };
  try { Object.defineProperty(window, "top", { get: function () { return window; } }); } catch (e) {}
})();
"""

def injetar_guarda_embed(html: str, page_url: str) -> str:
    js = EMBED_GUARD_JS.replace("__PAGE__", json.dumps(page_url)).replace("__ADS__", json.dumps(list(AD_HOSTS)))
    guarda = f'<base href="{MEGAPLAY_BASE}/"><script>{js}</script>'
    def tira_anuncio(m):
        return "" if host_de_anuncio(urljoin(MEGAPLAY_BASE + "/", m.group(1))) else m.group(0)
    html = re.sub(r'<script\b[^>]*\bsrc=["\']([^"\']+)["\'][^>]*>\s*</script>', tira_anuncio, html, flags=re.IGNORECASE)
    novo, qtd = re.subn(r"(<head[^>]*>)", lambda m: m.group(1) + guarda, html, count=1, flags=re.IGNORECASE)
    return novo if qtd else guarda + html

@app.get("/api/embed")
def api_embed(url: str = Query(...)):
    parts = urlparse(url)
    if parts.scheme != "https" or (parts.hostname or "").lower() not in EMBED_HOSTS or not parts.path.startswith("/stream/"):
        raise HTTPException(status_code=400, detail="Embed não permitido.")
    try:
        r = SESSION.get(url, headers={"Referer": MEGAPLAY_BASE + "/"}, timeout=15)
    except requests.RequestException as error:
        raise HTTPException(status_code=502, detail=f"Não foi possível abrir o player: {error}")
    if r.status_code != 200:
        raise HTTPException(status_code=r.status_code, detail=f"O player respondeu HTTP {r.status_code}.")
    return HTMLResponse(content=injetar_guarda_embed(r.text, url), headers={"Cache-Control": "no-store"})

@app.api_route("/api/embed/raw", methods=["GET", "POST"])
async def api_embed_raw(request: Request, url: str = Query(...), referer: str = Query("")):
    if url == "about:blank" or host_de_anuncio(url):
        return Response(content=b"", status_code=204)
    if not host_publico(url):
        raise HTTPException(status_code=400, detail="Endereço não permitido.")
    extra = {n: request.headers[n] for n in ("Content-Type", "X-Requested-With") if request.headers.get(n)}
    corpo = await request.body() if request.method == "POST" else None
    r = cdn_request(request.method, url, referer or MEGAPLAY_BASE + "/", data=corpo, extra=extra, timeout=20)
    return Response(content=r.content, status_code=r.status_code, media_type=(r.headers.get("Content-Type") or "application/octet-stream").split(";")[0].strip())

@app.get("/api/anime-stream-debug")
def api_anime_stream_debug(anilist_id: int = Query(..., ge=1), episode: int = Query(..., ge=1), audio: str = Query("sub")):
    """Diagnóstico: mostra o que o servidor recebe do player (abra no navegador e me mande o resultado)."""
    page_url = f"{MEGAPLAY_BASE}/stream/ani/{anilist_id}/{episode}/{'dub' if audio == 'dub' else 'sub'}"
    info: dict = {"page_url": page_url}
    try:
        page = SESSION.get(page_url, headers={"Referer": MEGAPLAY_BASE + "/"}, timeout=15)
        info.update(page_status=page.status_code, page_len=len(page.text), data_ids=re.findall(r'data-[a-z-]*id=["\']([^"\']+)["\']', page.text)[:5],
                    scripts=re.findall(r'<script[^>]+src=["\']([^"\']+)', page.text)[:12], page_head=page.text[:600])
        ids = info["data_ids"]
        if ids:
            r2 = SESSION.get(f"{MEGAPLAY_BASE}/stream/getSources", params={"id": ids[0]}, headers={"Referer": page_url, "X-Requested-With": "XMLHttpRequest"}, timeout=15)
            info.update(sources_status=r2.status_code, sources_body=r2.text[:600])
    except requests.RequestException as error:
        info["error"] = str(error)
    return info

@app.get("/api/anime-genres")
def api_anime_genres():
    global ANILIST_GENRES_CACHE
    if ANILIST_GENRES_CACHE and time.time() - ANILIST_GENRES_CACHE[0] < 86400:
        return {"genres": ANILIST_GENRES_CACHE[1]}
    payload = solicitar_anilist("query { GenreCollection }")
    data = payload.get("data")
    genres = data.get("GenreCollection") if isinstance(data, dict) else None
    if not isinstance(genres, list):
        raise HTTPException(status_code=502, detail="A lista de gêneros do AniList veio em formato inválido.")
    normalized_genres = sorted(
        {genre.strip() for genre in genres if isinstance(genre, str) and genre.strip()},
        key=str.casefold,
    )
    ANILIST_GENRES_CACHE = (time.time(), normalized_genres)
    return {"genres": normalized_genres}

@app.get("/api/anime-catalog")
def api_anime_catalog(
    q: str = Query("", max_length=120),
    genre: str = Query("", max_length=40),
    page: int = Query(1, ge=1, le=20),
    anilist_id: Optional[int] = Query(None, ge=1),
):
    query = q.strip()
    selected_genre = genre.strip()
    normalized_query = normalizar_termo_busca(query)
    if query and not normalized_query:
        return {"items": [], "page": page, "has_more": False}
    cache_key = f"{anilist_id or ''}:{page}:{query.casefold()}:{selected_genre.casefold()}"
    with ANILIST_CACHE_LOCK:
        cached = ANILIST_CACHE.get(cache_key)
        if cached and time.time() - cached[0] < 900:
            return cached[1]

    anime_fields = """
      fragment AnimeCatalogFields on Media {
        id
        idMal
        title { romaji english native }
        description(asHtml: false)
        episodes
        nextAiringEpisode { episode }
        status
        seasonYear
        averageScore
        genres
        coverImage { large extraLarge }
        bannerImage
        siteUrl
        trailer { id site }
      }
    """
    if anilist_id is not None:
        graphql_query = """
          query ($id: Int) {
            Media(id: $id, type: ANIME) { ...AnimeCatalogFields }
          }
        """ + anime_fields
        variables = {"id": anilist_id}
    else:
        graphql_query = """
          query ($page: Int, $search: String, $genres: [String], $sort: [MediaSort]) {
            Page(page: $page, perPage: 24) {
              pageInfo { hasNextPage }
              media(type: ANIME, search: $search, genre_in: $genres, sort: $sort) {
                ...AnimeCatalogFields
              }
            }
          }
        """ + anime_fields
        variables = {
            "page": page,
            "search": query or None,
            "genres": [selected_genre] if selected_genre else None,
            "sort": ["SEARCH_MATCH"] if query else ["POPULARITY_DESC"] if selected_genre else ["TRENDING_DESC"],
        }
    payload = solicitar_anilist(graphql_query, variables)
    data_payload = payload.get("data") if isinstance(payload, dict) else None
    page_data = data_payload.get("Page", {}) if isinstance(data_payload, dict) else {}
    if anilist_id is not None:
        anime = data_payload.get("Media") if isinstance(data_payload, dict) else None
        media_items = [anime] if isinstance(anime, dict) else []
    else:
        media_items = page_data.get("media") if isinstance(page_data, dict) else None
    if not isinstance(media_items, list):
        raise HTTPException(status_code=502, detail="A resposta do catálogo de animes veio em formato inválido.")

    items = []
    for anime in media_items:
        if not isinstance(anime, dict):
            continue
        title_data = anime.get("title") or {}
        cover_data = anime.get("coverImage") or {}
        trailer_data = anime.get("trailer") or {}
        title_candidates = [
            title_data.get("english"),
            title_data.get("romaji"),
            title_data.get("native"),
        ]
        title_candidates = [str(title) for title in title_candidates if title]
        if normalized_query:
            display_title = next(
                (title for title in title_candidates if normalized_query in normalizar_termo_busca(title)),
                None,
            )
            if not display_title:
                continue
        else:
            display_title = title_candidates[0] if title_candidates else "Anime sem título"
        trailer_id = trailer_data.get("id")
        trailer_url = (
            f"https://www.youtube-nocookie.com/embed/{trailer_id}?rel=0&playsinline=1"
            if trailer_data.get("site") == "youtube"
            and isinstance(trailer_id, str)
            and re.fullmatch(r"[A-Za-z0-9_-]{11}", trailer_id)
            else None
        )
        items.append({
            "id": anime.get("id"),
            "mal_id": anime.get("idMal"),
            "title": display_title,
            "native_title": title_data.get("native"),
            "description": anime.get("description") or "",
            "episodes": anime.get("episodes"),
            "next_episode": (anime.get("nextAiringEpisode") or {}).get("episode"),
            "status": anime.get("status"),
            "year": anime.get("seasonYear"),
            "score": anime.get("averageScore"),
            "genres": anime.get("genres") if isinstance(anime.get("genres"), list) else [],
            "cover": cover_data.get("extraLarge") or cover_data.get("large"),
            "banner": anime.get("bannerImage"),
            "url": anime.get("siteUrl"),
            "trailer": trailer_url,
            "trailer_watch_url": f"https://www.youtube.com/watch?v={trailer_id}" if trailer_url else None,
        })

    page_info = (page_data.get("pageInfo") or {}) if anilist_id is None else {}
    result = {
        "items": items,
        "page": page,
        "has_more": bool(page_info.get("hasNextPage")) and (not normalized_query or bool(items)),
    }
    with ANILIST_CACHE_LOCK:
        if len(ANILIST_CACHE) > 300:
            ANILIST_CACHE.clear()
        ANILIST_CACHE[cache_key] = (time.time(), result)
    return result

@app.get("/api/anime-episodes")
def api_anime_episodes(
    mal_id: int = Query(..., ge=1),
    page: int = Query(1, ge=1, le=100),
):
    payload = solicitar_jikan(f"anime/{mal_id}/episodes", {"page": page})
    raw_episodes = payload.get("data")
    pagination = payload.get("pagination") or {}
    if not isinstance(raw_episodes, list) or not isinstance(pagination, dict):
        raise HTTPException(status_code=502, detail="A resposta dos episódios veio em formato inválido.")
    episodes = []
    for episode in raw_episodes:
        if not isinstance(episode, dict):
            continue
        episode_url = episode.get("url")
        if isinstance(episode_url, str):
            parsed_url = urlparse(episode_url)
            if parsed_url.scheme != "https" or parsed_url.hostname not in ("myanimelist.net", "www.myanimelist.net"):
                episode_url = None
        else:
            episode_url = None
        episodes.append({
            "number": episode.get("mal_id"),
            "title": episode.get("title") or episode.get("title_romanji") or "",
            "title_japanese": episode.get("title_japanese") or "",
            "aired": episode.get("aired"),
            "url": episode_url,
        })
    return {
        "episodes": episodes,
        "page": page,
        "has_next_page": bool(pagination.get("has_next_page")),
    }

@app.get("/api/discover")
def api_discover(page: int = Query(1, ge=1, le=60), order: str = Query("popular")):
    order = "recentes" if order == "recentes" else "popular"
    chave = f"{order}:{page}"
    with PREVIEW_LOCK:
        hit = DISCOVER_CACHE.get(chave)
        if hit and time.time() - hit[0] < 600: return hit[1]
    try:
        itens = gm_listar(order, page)
    except Exception as e:
        raise HTTPException(status_code=502, detail=str(e))
    res = {"page": page, "has_more": bool(itens), "items": itens}
    if itens:
        with PREVIEW_LOCK: DISCOVER_CACHE[chave] = (time.time(), res)
    return res

@app.get("/api/genre")
def api_genre(genre: str = Query(...), page: int = Query(1, ge=1, le=60)):
    if genre not in GM_GENEROS:
        raise HTTPException(status_code=400, detail="Gênero inválido.")
    chave = f"genre:{genre}:{page}"
    with PREVIEW_LOCK:
        hit = DISCOVER_CACHE.get(chave)
        if hit and time.time() - hit[0] < 600: return hit[1]
    try:
        itens = gm_listar(page=page, genre=genre)
    except Exception as e:
        raise HTTPException(status_code=502, detail=str(e))
    res = {"genre": genre, "page": page, "has_more": bool(itens), "items": itens}
    if itens:
        with PREVIEW_LOCK: DISCOVER_CACHE[chave] = (time.time(), res)
    return res

@app.get("/api/brief")
def api_brief(url: str = Query(...), source: Optional[str] = Query(None)):
    """Resumo curto de uma obra (sinopse, banner, status) para os cards da página Início."""
    with PREVIEW_LOCK:
        if url in BRIEF_CACHE: return BRIEF_CACHE[url]
    try:
        fonte = source or ("GoMangas" if "gomangas.com" in url else "MangaLivre")
        d = gm_detalhes(url) if fonte == "GoMangas" or "gomangas.com" in url else ml_detalhes(url)
    except Exception as e:
        raise HTTPException(status_code=502, detail=str(e))
    res = {"titulo": d.get("titulo"), "capa": d.get("capa"), "banner": d.get("banner"),
           "sinopse": resumir_texto(d.get("sinopse", "")), "status": (d.get("infos") or {}).get("Status")}
    with PREVIEW_LOCK:
        if len(BRIEF_CACHE) > 800: BRIEF_CACHE.clear()
        BRIEF_CACHE[url] = res
    return res

@app.get("/api/proxy-image")
def api_proxy_image(url: str = Query(...), referer: Optional[str] = Query(None), download: int = Query(0), filename: str = Query("imagem.jpg")):
    if not url.startswith(("http://", "https://")): raise HTTPException(status_code=400)
    ref = referer or ("https://gomangas.com/" if "gomangas.com" in url else "https://mangalivre.to/")
    try:
        r = SESSION.get(url, headers={"Referer": ref, "Accept": "image/*"}, timeout=15)
        if r.status_code != 200 or not r.content:
            if download == 1: raise HTTPException(status_code=502, detail=f"O servidor da imagem respondeu HTTP {r.status_code}.")
            print(Fore.YELLOW + f"[!] Imagem indisponível em {urlparse(url).hostname or 'host desconhecido'} (HTTP {r.status_code}).")
            return resposta_imagem_indisponivel()
        content_type = r.headers.get("Content-Type", "image/jpeg").split(";")[0].strip()
        if not content_type.startswith("image/"):
            if download == 1: raise HTTPException(status_code=502, detail="A origem não retornou um arquivo de imagem.")
            print(Fore.YELLOW + f"[!] Conteúdo inválido ao buscar imagem em {urlparse(url).hostname or 'host desconhecido'}.")
            return resposta_imagem_indisponivel()
        resp_headers = {"Cache-Control": "public, max-age=86400"}
        if download == 1:
            ext = content_type.split("/")[-1].replace("jpeg", "jpg")
            resp_headers["Content-Disposition"] = f'attachment; filename="{limpar_nome_arquivo(Path(filename).stem)}.{ext}"'
        return Response(content=r.content, media_type=content_type, headers=resp_headers)
    except HTTPException: raise
    except Exception as e:
        if download == 1: raise HTTPException(status_code=502, detail=f"Não foi possível carregar a imagem: {e}")
        print(Fore.YELLOW + f"[!] Falha ao buscar imagem em {urlparse(url).hostname or 'host desconhecido'}: {e}")
        return resposta_imagem_indisponivel()

def resposta_imagem_indisponivel() -> Response:
    placeholder = """<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 320 220"><rect width="320" height="220" rx="18" fill="#f1f5f9"/><rect x="95" y="46" width="130" height="98" rx="12" fill="#e2e8f0" stroke="#94a3b8" stroke-width="4"/><circle cx="185" cy="76" r="11" fill="#94a3b8"/><path d="m105 132 35-36 24 24 16-16 35 34" fill="none" stroke="#94a3b8" stroke-width="7" stroke-linecap="round" stroke-linejoin="round"/><text x="160" y="183" text-anchor="middle" fill="#64748b" font-family="system-ui,sans-serif" font-size="16" font-weight="600">Imagem indisponível</text></svg>"""
    return Response(
        content=placeholder,
        media_type="image/svg+xml",
        headers={"Cache-Control": "no-store", "X-Syndra-Image-Fallback": "1"},
    )

@app.post("/api/download")
def api_download(req: DownloadRequest, device_id: str = Query("legacy")):
    if not req.capitulos: raise HTTPException(status_code=400)
    chapter_limit = PRO_DOWNLOAD_CHAPTER_LIMIT if is_pro_access_token(req.token) else FREE_DOWNLOAD_CHAPTER_LIMIT
    if len(req.capitulos) > chapter_limit:
        raise HTTPException(status_code=400, detail=f"Seu plano permite no máximo {chapter_limit} capítulos por lote.")
    download_root = device_download_dir(device_id)
    task_id = uuid.uuid4().hex[:10]
    caps_dicts = [{"nome": c.nome, "url": c.url} for c in req.capitulos]
    task_info = {
        "id": task_id, "manga_titulo": req.manga_titulo, "fonte": req.fonte, "formato": req.formato,
        "status": "queued", "message": "Na fila...", "chapter_index": 0, "total_chapters": len(caps_dicts),
        "current_chapter": "", "page_index": 0, "total_pages": 0, "files": [], "errors": [],
        "created_at": time.time(), "updated_at": time.time(), "_device_id": device_id
    }
    with TASKS_LOCK: TASKS[task_id] = task_info
    DOWNLOAD_EXECUTOR.submit(executar_tarefa_download, task_id, req.manga_titulo, req.fonte, caps_dicts, req.formato, download_root, req.nova_copia)
    return {"task_id": task_id, "task": {key: value for key, value in task_info.items() if key != "_device_id"}}

@app.get("/api/tasks")
def api_tasks(device_id: str = Query("legacy")):
    with TASKS_LOCK:
        lista = [
            {key: value for key, value in task.items() if key != "_device_id"}
            for task in sorted(TASKS.values(), key=lambda t: t["created_at"], reverse=True)
            if task.get("_device_id", "legacy") == device_id
        ]
    return {"tasks": lista}

@app.delete("/api/tasks/{task_id}")
def api_delete_task(task_id: str, device_id: str = Query("legacy")):
    with TASKS_LOCK:
        if task_id in TASKS:
            if TASKS[task_id].get("_device_id", "legacy") != device_id:
                raise HTTPException(status_code=404)
            if TASKS[task_id]["status"] == "running": raise HTTPException(status_code=409)
            del TASKS[task_id]; return {"ok": True}
    raise HTTPException(status_code=404)

def extrair_thumb_pdf(pdf_path: Path, thumb_path: Path, page_idx: int = 1) -> Optional[Path]:
    if thumb_path.exists(): return thumb_path
    try:
        data = pdf_path.read_bytes()
        objs = re.findall(rb'<<(.*?/Subtype\s*/Image.*?)>>\s*stream\r?\n(.*?)\r?\nendstream', data, re.S)
        if not objs: return None
        hdr, stream = objs[page_idx] if len(objs) > page_idx else objs[0]
        ml = re.search(rb'/Length\s+(\d+)', hdr)
        if ml: stream = stream[:int(ml.group(1))]
        if b'/DCTDecode' in hdr or b'/JPXDecode' in hdr:
            img = Image.open(io.BytesIO(stream))
        else:
            raw = zlib.decompress(stream) if b'/FlateDecode' in hdr else stream
            mw, mh = re.search(rb'/Width\s+(\d+)', hdr), re.search(rb'/Height\s+(\d+)', hdr)
            if not mw or not mh: return None
            mode = 'L' if b'/DeviceGray' in hdr else ('CMYK' if b'/DeviceCMYK' in hdr else 'RGB')
            img = Image.frombytes(mode, (int(mw.group(1)), int(mh.group(1))), raw)
        img = img.convert('RGB'); img.thumbnail((420, 630)); thumb_path.parent.mkdir(parents=True, exist_ok=True); img.save(thumb_path, 'JPEG', quality=82); img.close()
        return thumb_path
    except Exception: return None

@app.get("/api/library")
def api_library(device_id: str = Query("legacy")):
    obras = []
    root = device_download_dir(device_id)
    if not root.exists(): return {"library": []}
    for pasta in sorted(root.iterdir()):
        if not pasta.is_dir() or pasta.name.startswith('.'): continue
        itens, cover_rel = [], None
        for item in sorted(pasta.iterdir(), key=lambda x: x.stat().st_mtime, reverse=True):
            if item.name.startswith('.'): continue
            rel = item.relative_to(root).as_posix()
            if item.is_file():
                chap_cov = None
                if item.suffix.lower() == '.pdf':
                    th = extrair_thumb_pdf(item, pasta / '.thumbs' / f'{item.stem}.jpg', 1)
                    if th:
                        chap_cov = th.relative_to(root).as_posix()
                        if not cover_rel: cover_rel = chap_cov
                elif item.suffix.lower() in ('.webp','.jpg','.jpeg','.png','.avif') and not cover_rel:
                    cover_rel = rel
                itens.append({"name": item.name, "type": item.suffix.lstrip('.').lower() or "file", "size_kb": round(item.stat().st_size / 1024, 1), "rel_path": rel, "cover": chap_cov})
            elif item.is_dir():
                imgs = [f for f in sorted(item.iterdir()) if f.is_file() and f.suffix.lower() in ('.webp','.jpg','.jpeg','.png','.avif')]
                chap_cov = (imgs[1] if len(imgs) > 1 else imgs[0]).relative_to(root).as_posix() if imgs else None
                if chap_cov and not cover_rel: cover_rel = imgs[0].relative_to(root).as_posix()
                qtd = len([f for f in item.iterdir() if f.is_file()])
                itens.append({"name": item.name, "type": "folder", "size_kb": round(sum(f.stat().st_size for f in item.iterdir() if f.is_file()) / 1024, 1), "rel_path": rel, "items_count": qtd, "cover": chap_cov})
        if itens: obras.append({"manga": pasta.name, "cover": cover_rel, "items": itens})
    return {"library": obras}

@app.delete("/api/library")
def api_delete_library_item(path: str = Query(..., min_length=1, max_length=2048), device_id: str = Query("legacy")):
    input_path = Path(path)
    if input_path.is_absolute() or any(part in ("..", ".") or part.startswith(".") for part in input_path.parts):
        raise HTTPException(status_code=400, detail="Esse caminho não pode ser excluído.")
    device_root = device_download_dir(device_id)
    root = device_root.resolve()
    requested = device_root / path
    if requested.is_symlink():
        raise HTTPException(status_code=400, detail="Não é permitido excluir links simbólicos.")
    target = requested.resolve()
    try:
        relative = target.relative_to(root)
    except ValueError:
        raise HTTPException(status_code=403, detail="O caminho precisa estar dentro da biblioteca offline.")
    if not relative.parts or any(part.startswith(".") for part in relative.parts):
        raise HTTPException(status_code=400, detail="Esse caminho não pode ser excluído.")
    if not target.exists():
        raise HTTPException(status_code=404, detail="Arquivo offline não encontrado.")
    if not target.is_file() and not target.is_dir():
        raise HTTPException(status_code=400, detail="O caminho não aponta para um arquivo ou pasta.")
    try:
        if target.is_dir():
            shutil.rmtree(target)
        else:
            target.unlink()
        parent = target.parent
        while parent != root and root in parent.parents:
            try:
                parent.rmdir()
            except OSError:
                break
            parent = parent.parent
    except OSError as error:
        raise HTTPException(status_code=500, detail=f"Não foi possível excluir o arquivo offline: {error}")
    return {"ok": True}

@app.get("/api/file")
def api_file(path: str = Query(...), device_id: str = Query("legacy")):
    device_root = device_download_dir(device_id)
    alvo = (device_root / path).resolve()
    try: alvo.relative_to(device_root.resolve())
    except ValueError: raise HTTPException(status_code=403)
    if not alvo.exists() or not alvo.is_file(): raise HTTPException(status_code=404)
    disp = "inline" if alvo.suffix.lower() == ".pdf" else "attachment"
    return FileResponse(path=alvo, filename=alvo.name, content_disposition_type=disp)

@app.get("/api/offline-chapter-pages")
def api_offline_chapter_pages(path: str = Query(...), device_id: str = Query("legacy")):
    device_root = device_download_dir(device_id)
    pasta = (device_root / path).resolve()
    try: pasta.relative_to(device_root.resolve())
    except ValueError: raise HTTPException(status_code=403)
    if not pasta.exists() or not pasta.is_dir(): raise HTTPException(status_code=404)
    extensoes = {".webp", ".jpg", ".jpeg", ".png", ".avif"}
    paginas = sorted((item for item in pasta.iterdir() if item.is_file() and item.suffix.lower() in extensoes), key=lambda item: item.name.lower())
    if not paginas: raise HTTPException(status_code=404, detail="Nenhuma página offline encontrada.")
    return {"pages": [item.relative_to(device_root).as_posix() for item in paginas]}

# =============================================================================
# 7. INTERFACE WEB EMBUTIDA (Cards Netflix para Downloads & Biblioteca)
# =============================================================================
HTML_PAGE = r"""<!DOCTYPE html>
<html lang="pt-BR">
<head>
  <meta charset="UTF-8" />
  <meta name="viewport" content="width=device-width, initial-scale=1.0, viewport-fit=cover" />
  <title>Syndra</title>
  <meta name="theme-color" content="#111827" />
  <meta name="apple-mobile-web-app-capable" content="yes" />
  <meta name="mobile-web-app-capable" content="yes" />
  <link rel="manifest" href="./manifest.webmanifest" />
  <link rel="icon" type="image/svg+xml" href="data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 64 64'%3E%3Ctext x='32' y='50' text-anchor='middle' font-family='Arial,sans-serif' font-size='56' font-weight='800' fill='%23000'%3ES%3C/text%3E%3C/svg%3E" />
  <script>
    try {
      document.documentElement.dataset.theme = localStorage.getItem("syndra_theme") === "dark" ? "dark" : "light";
    } catch (_) {
      document.documentElement.dataset.theme = "light";
    }
  </script>
  <style>
    :root {
      color-scheme: light;
      --bg: #f8fafc;
      --bg-card: #ffffff;
      --border: #e2e8f0;
      --text: #0f172a;
      --muted: #64748b;
      --primary: #2563eb;
      --primary-hover: #1d4ed8;
      --accent: #7c3aed;
      --success: #059669;
      --danger: #dc2626;
      --radius: 0px;
    }
    * { box-sizing: border-box; margin: 0; padding: 0; }
    body { font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, Inter, sans-serif; background: var(--bg); color: var(--text); min-height: 100vh; line-height: 1.5; }
    a { color: inherit; text-decoration: none; }
    button { font-family: inherit; cursor: pointer; border: none; }
    input, select { font-family: inherit; }

    .navbar { position: sticky; top: 0; z-index: 50; background: rgba(255,255,255,0.92); backdrop-filter: blur(12px); border-bottom: 1px solid var(--border); padding: 16px 32px; display: flex; align-items: center; justify-content: space-between; gap: 16px; flex-wrap: wrap; box-shadow: 0 1px 3px rgba(0,0,0,0.02); }
    .brand-group { display: flex; align-items: center; gap: 8px; }
    .brand { display: flex; align-items: center; gap: 12px; font-size: 1.35rem; font-weight: 800; color: #1e293b; cursor: pointer; }
    .brand-badge { background: linear-gradient(135deg, var(--primary), var(--accent)); color: #fff; padding: 4px 10px; border-radius: 4px; font-size: 0.72rem; font-weight: 700; text-transform: uppercase; }
    .access-status { width: 34px; height: 34px; display: grid; place-items: center; border: 0; color: var(--muted); background: transparent; transition: color 0.2s; }
    .access-status:hover { color: var(--primary); }
    .access-status svg { width: 18px; height: 18px; display: block; }
    .access-status.validated { color: var(--success); }
    .access-logout { width: 34px; height: 34px; display: grid; place-items: center; border: 1px solid transparent; border-radius: 50%; color: var(--muted); background: transparent; transition: color 0.2s, border-color 0.2s, background 0.2s; }
    .access-logout:hover { color: var(--danger); border-color: rgba(220,38,38,0.25); background: var(--bg); }
    .access-logout svg { width: 18px; height: 18px; display: block; }
    .api-settings-button { position: relative; width: 36px; height: 36px; display: grid; place-items: center; flex: 0 0 auto; color: var(--muted); background: transparent; border: 1px solid transparent; border-radius: 50%; transition: color 0.2s, background 0.2s, border-color 0.2s; }
    .api-settings-button:hover { color: var(--primary); background: var(--bg); border-color: var(--border); }
    .api-settings-button svg { width: 19px; height: 19px; display: block; }
    .api-nav-dot { position: absolute; right: 1px; bottom: 1px; width: 9px; height: 9px; border: 2px solid var(--bg-card); border-radius: 50%; background: var(--danger); }
    .api-nav-dot.online { background: var(--success); }
    .connection-status { display: inline-flex; align-items: center; gap: 7px; min-height: 32px; padding: 0 10px; border: 1px solid var(--border); border-radius: 99px; background: #f8fafc; color: var(--muted); font-size: .74rem; font-weight: 750; white-space: nowrap; }
    .connection-status:hover { border-color: var(--primary); }
    .connection-status-dot { width: 8px; height: 8px; flex: 0 0 auto; border-radius: 50%; background: var(--danger); }
    .connection-status.online { color: #047857; background: #ecfdf5; border-color: #a7f3d0; }
    .connection-status.online .connection-status-dot { background: var(--success); }
    .connection-status.checking { color: #92400e; background: #fffbeb; border-color: #fde68a; }
    .connection-status.checking .connection-status-dot { background: #f59e0b; animation: connection-pulse 1.2s ease-in-out infinite; }
    .connection-status.offline { color: #b91c1c; background: #fef2f2; border-color: #fecaca; }
    .connection-status.offline .connection-status-dot { background: var(--danger); }
    @keyframes connection-pulse { 50% { opacity: .35; } }
    .theme-toggle { width: 36px; height: 36px; display: grid; place-items: center; flex: 0 0 auto; color: var(--muted); background: transparent; border: 1px solid transparent; transition: color 0.2s, background 0.2s, border-color 0.2s; }
    .theme-toggle:hover { color: var(--primary); background: var(--bg); border-color: var(--border); }
    .theme-toggle svg { width: 19px; height: 19px; display: block; }

    .nav-tabs { display: flex; gap: 4px; flex-wrap: wrap; }
    .tab-btn { position: relative; background: transparent; color: var(--muted); border: none; padding: 8px 16px; font-weight: 600; font-size: 0.92rem; transition: color 0.2s; display: flex; align-items: center; gap: 6px; cursor: pointer; }
    .tab-btn::after { content: ""; position: absolute; bottom: 0; left: 16px; right: 16px; height: 2px; background: var(--primary); transform: scaleX(0); transition: transform 0.25s ease-in-out; }
    .tab-btn:hover { color: var(--primary); }
    .tab-btn:hover::after, .tab-btn.active::after { transform: scaleX(1); }
    .tab-btn.active { color: var(--primary); }
    .badge-count { background: #e0e7ff; color: var(--primary); padding: 1px 7px; border-radius: 99px; font-size: 0.75rem; font-weight: 700; }

    .container { max-width: 1280px; margin: 0 auto; padding: 32px 24px; }
    .site-footer { margin-top: 48px; padding: 24px 28px; display: flex; justify-content: space-between; align-items: center; gap: 18px 28px; flex-wrap: wrap; border: 1px solid var(--border); border-top: 3px solid var(--primary); background: linear-gradient(135deg, #fff, #f8fafc); }
    .site-footer-brand { display: flex; align-items: baseline; flex-wrap: wrap; gap: 8px; }
    .site-footer-name { color: var(--text); font-size: 1.2rem; font-weight: 800; letter-spacing: -0.03em; }
    .site-footer-caption { color: var(--muted); font-size: 0.9rem; }
    .site-footer a { color: var(--primary); font-weight: 650; text-decoration: none; }
    .site-footer a:hover { color: var(--primary-hover); text-decoration: underline; }
    .site-footer-contact { display: flex; flex-wrap: wrap; gap: 8px 20px; align-items: center; }
    .site-footer-help { width: 100%; margin: 0; color: var(--muted); font-size: 0.84rem; }
    .hidden { display: none !important; }

    #home-history-grid, #library-history-grid { display: flex; gap: 16px; overflow-x: auto; padding-bottom: 10px; }
    #home-history-grid .card, #library-history-grid .card { flex: 0 0 170px; }
    #recent-chapters-grid, #library-reading-grid { display: flex; gap: 16px; overflow-x: auto; padding-bottom: 10px; }
    #recent-chapters-grid .card, #library-reading-grid .card { flex: 0 0 220px; }

    .hero-carousel { position: relative; height: 320px; overflow: hidden; background: #0f172a; border: 1px solid var(--border); box-shadow: 0 4px 20px rgba(0,0,0,0.08); }
    .hc-slide { position: absolute; inset: 0; opacity: 0; pointer-events: none; transition: opacity 0.6s ease; background-size: cover; background-position: center; }
    .hc-slide.active { opacity: 1; pointer-events: auto; }
    .hc-slide.blur { filter: blur(0); }
    .hc-bg { position: absolute; inset: -30px; background-size: cover; background-position: center; filter: blur(24px) brightness(0.6); }
    .hc-bg.sharp { inset: 0; filter: brightness(0.7); }
    .hc-shade { position: absolute; inset: 0; background: linear-gradient(90deg, rgba(15,23,42,0.92) 0%, rgba(15,23,42,0.6) 55%, rgba(15,23,42,0.15) 100%); }
    .hc-content { position: relative; z-index: 2; height: 100%; display: flex; align-items: center; gap: 28px; padding: 32px 64px; color: #fff; }
    .hc-cover { height: 100%; max-height: 240px; aspect-ratio: 3/4; object-fit: cover; border: 2px solid rgba(255,255,255,0.9); box-shadow: 0 16px 35px rgba(0,0,0,0.4); background: #334155; flex-shrink: 0; }
    .hc-info { min-width: 0; max-width: 640px; }
    .hc-kicker { font-size: 0.72rem; font-weight: 800; letter-spacing: 0.12em; text-transform: uppercase; color: #fbbf24; margin-bottom: 8px; }
    .hc-title { font-size: 1.9rem; font-weight: 800; line-height: 1.15; margin-bottom: 10px; display: -webkit-box; -webkit-line-clamp: 2; -webkit-box-orient: vertical; overflow: hidden; }
    .hc-tags { display: flex; flex-wrap: wrap; gap: 6px; margin-bottom: 12px; }
    .hc-tags .pill { background: rgba(255,255,255,0.14); border-color: rgba(255,255,255,0.3); color: #fff; }
    .hc-desc { font-size: 0.95rem; line-height: 1.55; color: #e2e8f0; margin-bottom: 16px; display: -webkit-box; -webkit-line-clamp: 3; -webkit-box-orient: vertical; overflow: hidden; }
    .hc-arrow { position: absolute; top: 50%; transform: translateY(-50%); z-index: 5; width: 40px; height: 56px; background: rgba(15,23,42,0.55); color: #fff; font-size: 1.4rem; display: flex; align-items: center; justify-content: center; }
    .hc-arrow:hover { background: rgba(37,99,235,0.9); }
    .hc-prev { left: 0; } .hc-next { right: 0; }
    .hc-dots { position: absolute; bottom: 12px; left: 0; right: 0; z-index: 5; display: flex; justify-content: center; gap: 8px; }
    .hc-dot { width: 26px; height: 4px; background: rgba(255,255,255,0.35); padding: 0; }
    .hc-dot.active { background: #fff; }
    .hc-skeleton { height: 100%; display: flex; align-items: center; justify-content: center; color: #94a3b8; font-size: 0.95rem; }
    @media (max-width: 720px) {
      .hero-carousel { height: 380px; }
      .hc-content { padding: 24px 44px 40px; gap: 16px; align-items: flex-start; flex-direction: column; justify-content: center; }
      .hc-cover { display: none; }
      .hc-title { font-size: 1.4rem; }
    }

    .discover-grid { display: grid; grid-template-columns: repeat(auto-fill, minmax(min(100%, 460px), 1fr)); gap: 16px; }
    .dcard { position: relative; display: flex; gap: 16px; padding: 14px; min-height: 176px; background: var(--bg-card); border: 1px solid var(--border); overflow: hidden; cursor: pointer; transition: transform 0.2s ease, box-shadow 0.2s ease; }
    .dcard:hover { transform: translateY(-3px); border-color: var(--primary); box-shadow: 0 12px 30px rgba(0,0,0,0.08); }
    .dcard-bg { position: absolute; inset: -24px; background-size: cover; background-position: center; filter: blur(26px); opacity: 0.2; }
    .dcard-cover, .dcard-info { position: relative; z-index: 1; }
    .dcard-cover { width: 108px; flex-shrink: 0; aspect-ratio: 3/4; object-fit: cover; background: #e2e8f0; align-self: flex-start; box-shadow: 0 6px 18px rgba(0,0,0,0.15); }
    .dcard-nocover { display: flex; align-items: center; justify-content: center; color: var(--muted); font-size: 0.75rem; text-align: center; padding: 6px; }
    .dcard-info { display: flex; flex-direction: column; gap: 8px; min-width: 0; flex: 1; }
    .dcard-title { font-weight: 800; font-size: 1.05rem; color: #0f172a; display: -webkit-box; -webkit-line-clamp: 2; -webkit-box-orient: vertical; overflow: hidden; }
    .dcard-tags { display: flex; flex-wrap: wrap; gap: 5px; }
    .dcard-desc { font-size: 0.86rem; color: #334155; line-height: 1.5; display: -webkit-box; -webkit-line-clamp: 4; -webkit-box-orient: vertical; overflow: hidden; }
    .dcard-desc.loading { color: var(--muted); font-style: italic; }
    .dcard-foot { margin-top: auto; display: flex; gap: 8px; align-items: center; justify-content: space-between; }
    .tag-new { background: #fef3c7; border-color: #fcd34d; color: #92400e; font-weight: 700; }
    .tag-anime { background: #ede9fe; border-color: #c4b5fd; color: #5b21b6; font-weight: 700; }
    [data-theme="dark"] .tag-anime { background: #2e1065; border-color: #6d28d9; color: #ddd6fe; }
    .feed-status { text-align: center; color: var(--muted); font-size: 0.9rem; padding: 24px 0; }
    .search-launches { display: grid; grid-template-columns: minmax(0, 1fr); gap: 18px; max-width: 1000px; margin: 0 auto; }
    .search-launch-card { min-height: 270px; padding: 20px; align-items: center; }
    .search-launch-card .dcard-cover { width: 170px; max-height: 250px; align-self: center; }
    .search-launch-card .dcard-title { font-size: clamp(1.25rem, 2.4vw, 1.8rem); }
    .search-launch-card .dcard-desc { -webkit-line-clamp: 3; font-size: 0.95rem; }
    .home-launch-interstitial { grid-column: 1 / -1; width: min(100%, 1000px); justify-self: center; }
    .home-launch-interstitial .section-header { margin-top: 8px; }
    @media (max-width: 720px) {
      .search-launch-card { min-height: 0; padding: 12px; gap: 12px; }
      .search-launch-card .dcard-cover { width: 112px; max-height: none; }
      .search-launch-card .dcard-info { gap: 6px; }
    }

    .search-box { background: var(--bg-card); border: 1px solid var(--border); padding: 20px; display: flex; gap: 12px; flex-wrap: wrap; align-items: center; box-shadow: 0 4px 20px rgba(0,0,0,0.04); }
    .search-input { flex: 1; min-width: 240px; background: #f8fafc; color: var(--text); border: 1px solid var(--border); padding: 12px 16px; font-size: 1rem; outline: none; }
    .search-input:focus { border-color: var(--primary); background: #fff; }
    .select-input { background: #f8fafc; color: var(--text); border: 1px solid var(--border); padding: 12px 14px; font-size: 0.95rem; outline: none; }

    .btn { background: var(--primary); color: #fff; padding: 12px 20px; font-weight: 600; font-size: 0.92rem; transition: background 0.2s; display: inline-flex; align-items: center; justify-content: center; gap: 8px; }
    .btn:hover { background: var(--primary-hover); }
    .btn:disabled { opacity: 0.55; cursor: not-allowed; }
    .btn-secondary { background: #e2e8f0; border: 1px solid #cbd5e1; color: #334155; }
    .btn-secondary:hover { background: #cbd5e1; }
    .btn-accent { background: var(--accent); color: #fff; }
    .btn-success { background: var(--success); color: #fff; }
    .btn-danger { background: rgba(220,38,38,0.1); color: var(--danger); border: 1px solid rgba(220,38,38,0.3); }
    .btn-sm { padding: 7px 12px; font-size: 0.82rem; }

    .section-header { margin: 28px 0 16px; display: flex; justify-content: space-between; align-items: center; flex-wrap: wrap; gap: 10px; }
    .section-header h2 { font-size: 1.4rem; font-weight: 800; color: #0f172a; }

    .grid { display: grid; grid-template-columns: repeat(auto-fill, minmax(210px, 1fr)); gap: 20px; }
    .card { background: var(--bg-card); border: 1px solid var(--border); overflow: hidden; transition: transform 0.2s ease, box-shadow 0.2s ease; display: flex; flex-direction: column; cursor: pointer; }
    .card:hover { transform: translateY(-4px); border-color: var(--primary); box-shadow: 0 12px 30px rgba(0,0,0,0.08); }
    .card-thumb { position: relative; width: 100%; aspect-ratio: 3/4; background: #e2e8f0; overflow: hidden; }
    .card-thumb img { width: 100%; height: 100%; object-fit: cover; display: block; }
    .card-no-img { width: 100%; height: 100%; display: flex; align-items: center; justify-content: center; color: var(--muted); font-size: 0.85rem; padding: 12px; text-align: center; }
    .source-tag { position: absolute; top: 10px; left: 10px; padding: 3px 9px; font-size: 0.72rem; font-weight: 700; color: #fff; }
    .source-offline { background: #475569; }
    .rating-tag { position: absolute; top: 10px; right: 10px; background: rgba(15,23,42,0.85); color: #fbbf24; padding: 3px 8px; font-size: 0.75rem; font-weight: 700; display: flex; align-items: center; gap: 3px; }
    .card-body { padding: 14px; display: flex; flex-direction: column; gap: 6px; flex: 1; }
    .card-title { font-weight: 700; font-size: 0.98rem; color: #0f172a; display: -webkit-box; -webkit-line-clamp: 2; -webkit-box-orient: vertical; overflow: hidden; }
    .card-meta { font-size: 0.78rem; color: var(--muted); }
    .pill-row { display: flex; flex-wrap: wrap; gap: 5px; margin-top: auto; padding-top: 6px; }
    .pill { background: #f1f5f9; border: 1px solid var(--border); color: #475569; padding: 2px 8px; border-radius: 99px; font-size: 0.72rem; }

    .hero-panel { position: relative; border: 1px solid var(--border); background: var(--bg-card); margin-top: 14px; box-shadow: 0 4px 20px rgba(0,0,0,0.04); }
    .hero-banner-bg { position: relative; width: 100%; min-height: 320px; background-size: cover; background-position: center; display: flex; align-items: flex-end; }
    .hero-banner-overlay { position: absolute; inset: 0; background: linear-gradient(180deg, rgba(255,255,255,0.1) 0%, rgba(255,255,255,0.88) 70%, #ffffff 100%); }
    .hero-content { position: relative; z-index: 2; width: 100%; padding: 32px; display: flex; gap: 28px; align-items: flex-end; flex-wrap: wrap; }
    .hero-cover-wrap { width: 210px; flex-shrink: 0; display: flex; flex-direction: column; gap: 8px; }
    .hero-cover { width: 100%; aspect-ratio: 3/4; object-fit: cover; border: 2px solid #ffffff; box-shadow: 0 16px 35px rgba(0,0,0,0.15); background: #e2e8f0; }
    .hero-info { flex: 1; min-width: 260px; }
    .hero-title { font-size: 2.1rem; font-weight: 800; line-height: 1.15; color: #0f172a; margin-bottom: 12px; }
    .hero-actions { display: flex; flex-wrap: wrap; gap: 10px; margin: 14px 0; }
    .synopsis { color: #334155; font-size: 0.96rem; white-space: pre-line; margin-top: 14px; max-height: 200px; overflow-y: auto; line-height: 1.6; }
    .anime-adaptation { margin-top: 22px; padding: 22px; background: var(--bg-card); border: 1px solid var(--border); box-shadow: 0 4px 20px rgba(0,0,0,0.04); }
    .anime-adaptation-head { display: flex; justify-content: space-between; align-items: center; gap: 16px; flex-wrap: wrap; }
    .anime-adaptation-kicker { color: var(--primary); font-size: 0.72rem; font-weight: 800; letter-spacing: 0.12em; text-transform: uppercase; }
    .anime-adaptation-title { margin-top: 3px; color: var(--text); font-size: 1.25rem; font-weight: 800; }
    .anime-mal-link { display: inline-flex; align-items: center; gap: 7px; color: var(--primary); font-size: 0.88rem; font-weight: 700; }
    .anime-mal-link:hover { color: var(--primary-hover); text-decoration: underline; }
    .anime-mal-link svg { width: 18px; height: 18px; }
    .anime-player { position: relative; width: 100%; aspect-ratio: 16 / 9; margin-top: 16px; overflow: hidden; background: #0f172a; border: 1px solid var(--border); }
    .anime-player iframe { position: absolute; inset: 0; width: 100%; height: 100%; border: 0; }
    .anime-video-next { margin-top: 12px; }
    .anime-no-trailer { margin-top: 14px; color: var(--muted); font-size: 0.88rem; }
    .anime-catalog-toolbar { display: flex; flex-wrap: wrap; gap: 10px; margin: 18px 0 8px; }
    .anime-catalog-toolbar .search-input { flex: 1; min-width: 0; }
    .anime-catalog-toolbar .select-input { flex: 0 1 220px; min-width: min(100%, 180px); }
    .anime-genres-status { min-height: 20px; margin: 0 0 14px; }
    .anime-catalog-grid { display: grid; grid-template-columns: minmax(0, 1fr); gap: 18px; width: min(100%, 1000px); margin: 0 auto; }
    .anime-catalog-card { position: relative; width: 100%; min-height: 270px; cursor: pointer; }
    .anime-catalog-card:focus-visible { outline: 3px solid var(--primary); outline-offset: 3px; }
    .anime-catalog-backdrop { position: absolute; inset: 0; overflow: hidden; pointer-events: none; }
    .anime-catalog-backdrop img { width: 100%; height: 100%; object-fit: cover; filter: blur(2px); opacity: .14; }
    .anime-catalog-card .dcard-cover, .anime-catalog-card .dcard-info { position: relative; z-index: 1; }
    .anime-catalog-card .dcard-title { color: var(--text); font-size: clamp(1.25rem, 2.4vw, 1.8rem); }
    .anime-catalog-card .dcard-desc { color: var(--muted); -webkit-line-clamp: 3; font-size: .95rem; }
    .anime-catalog-card .dcard-tags .pill { font-size: .74rem; }
    .anime-detail-hero { position: relative; min-height: 350px; margin-top: 16px; overflow: hidden; color: #fff; background: #111827; border: 1px solid var(--border); border-radius: var(--radius); }
    .anime-detail-banner { position: absolute; inset: 0; width: 100%; height: 100%; object-fit: cover; opacity: .56; }
    .anime-detail-shade { position: absolute; inset: 0; background: linear-gradient(90deg, rgba(15,23,42,.96), rgba(15,23,42,.68) 65%, rgba(15,23,42,.28)), linear-gradient(0deg, rgba(15,23,42,.55), transparent 55%); }
    .anime-detail-content { position: relative; z-index: 1; min-height: 350px; display: flex; align-items: flex-end; gap: 24px; padding: 28px; }
    .anime-detail-cover { width: 160px; flex: 0 0 auto; aspect-ratio: 3/4; object-fit: cover; border: 2px solid rgba(255,255,255,.82); border-radius: 10px; box-shadow: 0 14px 34px rgba(0,0,0,.35); background: #334155; }
    .anime-detail-copy { min-width: 0; max-width: 760px; }
    .anime-detail-copy h2 { margin: 0 0 8px; font-size: clamp(1.45rem, 3.2vw, 2.4rem); line-height: 1.13; overflow-wrap: anywhere; }
    .anime-detail-copy .anime-detail-native { margin-bottom: 10px; color: #cbd5e1; }
    .anime-detail-copy .pill-row { justify-content: flex-start; margin: 0 0 12px; padding: 0; }
    .anime-detail-copy .pill { color: #f8fafc; background: rgba(255,255,255,.13); border-color: rgba(255,255,255,.28); }
    .anime-detail-copy .anime-detail-synopsis { max-width: 720px; max-height: 118px; overflow-y: auto; color: #e2e8f0; line-height: 1.55; white-space: pre-line; }
    .anime-detail-links { display: flex; flex-wrap: wrap; gap: 9px; margin-top: 14px; }
    .anime-detail-player-wrap { margin-top: 22px; }
    .anime-detail-player { position: relative; width: 100%; aspect-ratio: 16/9; overflow: hidden; background: #000; border: 1px solid var(--border); border-radius: var(--radius); }
    .anime-detail-player iframe { position: absolute; inset: 0; width: 100%; height: 100%; border: 0; }
    .anime-episodes-panel { margin-top: 22px; padding: 20px; background: var(--bg-card); border: 1px solid var(--border); border-radius: var(--radius); }
    .anime-episodes-list { display: grid; grid-template-columns: repeat(auto-fill, minmax(min(100%, 310px), 1fr)); gap: 9px; }
    .anime-episode-row { display: flex; align-items: center; justify-content: space-between; gap: 12px; min-width: 0; padding: 11px 13px; color: var(--text); background: var(--bg); border: 1px solid var(--border); border-radius: 10px; }
    .anime-episode-title { min-width: 0; font-size: .86rem; font-weight: 650; overflow-wrap: anywhere; }
    .anime-episode-meta { flex: 0 0 auto; color: var(--muted); font-size: .75rem; }
    .anime-episode-link { flex: 0 0 auto; color: var(--primary); font-size: .78rem; font-weight: 700; }
    .anime-episodes-pager { display: flex; justify-content: center; align-items: center; gap: 12px; margin-top: 16px; }
    .anime-episode-toolbar { display: flex; flex-wrap: wrap; align-items: center; gap: 8px; margin-bottom: 12px; }
    .anime-episode-toolbar .select-input { padding: 7px 12px; font-size: .86rem; }
    .anime-episode-status { color: var(--primary); font-size: .88rem; font-weight: 600; margin-bottom: 10px; min-height: 20px; }
    .anime-episode-player-area { margin-bottom: 16px; }
    .anime-episode-player-frame { width: 100%; aspect-ratio: 16 / 9; border: 1px solid var(--border); border-radius: var(--radius); background: #000; display: block; }
    .anime-episode-row.is-clickable { cursor: pointer; transition: border-color .15s, background .15s; }
    .anime-episode-row.is-clickable:hover { border-color: var(--primary); }
    .anime-episode-row.active { background: var(--primary); border-color: var(--primary); color: #fff; }
    .anime-episode-row.active .anime-episode-meta,
    .anime-episode-row.active .anime-episode-link,
    .anime-episode-row.active .anime-episode-play { color: #fff; }
    .anime-episode-actions { display: flex; align-items: center; gap: 10px; flex-shrink: 0; }
    .anime-episode-play { color: var(--primary); font-size: .78rem; font-weight: 700; }
    
    @media (max-width: 720px) {
      .anime-catalog-toolbar .search-input { flex: 1 1 100%; }
      .anime-catalog-toolbar .select-input { flex: 1 1 190px; }
      .anime-catalog-card { min-height: 0; padding: 12px; gap: 12px; }
      .anime-catalog-card .dcard-cover { width: 112px; max-height: none; }
      .anime-catalog-card .dcard-info { gap: 6px; }
      .anime-detail-content { min-height: 310px; gap: 14px; padding: 18px; }
      .anime-detail-hero { min-height: 310px; }
      .anime-detail-cover { width: 108px; }
      .anime-detail-copy .anime-detail-synopsis { max-height: 92px; font-size: .85rem; }
      .anime-episodes-panel { padding: 14px; }
    }
    .meta-grid { display: grid; grid-template-columns: repeat(auto-fill, minmax(200px, 1fr)); gap: 12px; padding: 20px 32px; border-top: 1px solid var(--border); background: #f8fafc; }
    .meta-item-label { font-size: 0.74rem; color: var(--muted); text-transform: uppercase; font-weight: 700; }
    .meta-item-val { font-size: 0.9rem; font-weight: 600; color: #1e293b; }

    .chapters-panel { margin-top: 24px; background: var(--bg-card); border: 1px solid var(--border); padding: 24px; box-shadow: 0 4px 20px rgba(0,0,0,0.04); }
    .chapters-toolbar { display: flex; flex-wrap: wrap; gap: 12px; align-items: center; justify-content: space-between; margin-bottom: 18px; padding-bottom: 16px; border-bottom: 1px solid var(--border); }
    .toolbar-group { display: flex; flex-wrap: wrap; gap: 8px; align-items: center; }
    .chapter-reader { margin-top: 20px; color: var(--text); }
    .reader-toolbar, .reader-controls { display: flex; align-items: center; justify-content: space-between; gap: 12px; flex-wrap: wrap; }
    .reader-toolbar { margin-bottom: 12px; padding: 12px 16px; background: var(--bg-card); border: 1px solid var(--border); }
    .reader-toolbar-actions { display: flex; align-items: center; gap: 8px; flex-wrap: wrap; }
    .reader-mode-options { display: flex; align-items: center; gap: 4px; padding: 3px; border: 1px solid var(--border); border-radius: 8px; }
    .reader-mode-options .reader-mode-active { background: var(--primary); color: #fff; }
    .reader-shortcut-hint { margin-top: 3px; color: var(--muted); font-size: 0.75rem; }
    .reader-title { font-size: 1.15rem; font-weight: 800; }
    .reader-counter { color: var(--muted); font-size: 0.9rem; }
    .reader-controls { width: 100%; max-width: 1100px; margin: 12px auto; }
    .reader-chapter-controls { padding: 10px 0; border-bottom: 1px solid var(--border); }
    .reader-image-frame { display: block; width: 100%; margin: 0 auto; text-align: center; background: var(--bg-card); touch-action: pan-y; }
    .reader-image { display: block; width: 100%; max-width: 1100px; height: auto; margin: 0 auto; }
    .reader-webtoon-page { position: relative; width: 100%; max-width: 1100px; min-height: 180px; margin: 0 auto 8px; background: var(--bg-card); }
    .reader-webtoon-page .reader-image { visibility: hidden; }
    .reader-webtoon-page .reader-image.reader-webtoon-loaded { visibility: visible; }
    .reader-webtoon-loading, .reader-webtoon-error { padding: 28px 16px; color: var(--muted); text-align: center; }
    .reader-webtoon-loading { position: absolute; inset: 0; display: grid; place-items: center; }
    .reader-webtoon-error { color: var(--danger, #b91c1c); }
    .reader-status { color: var(--muted); text-align: center; padding: 6px; }
    #chapter-reader:fullscreen { box-sizing: border-box; width: 100%; height: 100%; margin: 0; padding: 16px; overflow-y: auto; background: var(--bg-card); }
    #chapter-reader:fullscreen .reader-image { max-width: min(100%, 1400px); }
    #chapter-reader:fullscreen .reader-toolbar, #chapter-reader.reader-expanded-mode .reader-toolbar { position: sticky; top: 0; z-index: 10; }
    #chapter-reader.reader-expanded-mode { position: fixed; inset: 0; z-index: 90; box-sizing: border-box; width: 100vw; height: 100vh; height: 100dvh; margin: 0; padding: 16px; overflow-y: auto; background: var(--bg-card); }
    #chapter-reader.reader-expanded-mode .reader-image { max-width: min(100%, 1400px); }
    body.reader-expanded-active { overflow: hidden; }
    .chapter-card-actions { display: flex; gap: 6px; align-items: center; flex-shrink: 0; flex-wrap: wrap; justify-content: flex-end; }

    .slides-track { display: grid; grid-template-columns: repeat(4, minmax(0, 1fr)); gap: 18px; padding: 8px 0 16px; }
    @media (max-width: 1080px) { .slides-track { grid-template-columns: repeat(3, minmax(0, 1fr)); } }
    @media (max-width: 720px) { .slides-track { grid-template-columns: repeat(2, minmax(0, 1fr)); } }

    .netflix-card { background: #ffffff; border: 1px solid var(--border); transition: transform 0.2s ease, box-shadow 0.2s ease; display: flex; flex-direction: column; }
    .netflix-card:hover { transform: translateY(-4px); border-color: var(--primary); box-shadow: 0 12px 30px rgba(0,0,0,0.08); }
    .netflix-thumb { position: relative; width: 100%; aspect-ratio: 3/4; background: #e2e8f0; overflow: hidden; display: flex; align-items: center; justify-content: center; }
    .netflix-thumb img { width: 100%; height: 100%; object-fit: cover; object-position: top; }
    .netflix-badge { position: absolute; bottom: 8px; right: 8px; z-index: 2; background: rgba(15,23,42,0.85); color: #fff; padding: 2px 8px; font-size: 0.72rem; font-weight: 700; }
    .netflix-body { padding: 12px; display: flex; align-items: center; justify-content: space-between; background: #ffffff; border-top: 1px solid var(--border); }
    .netflix-title { font-weight: 700; font-size: 0.9rem; color: #0f172a; white-space: nowrap; overflow: hidden; text-overflow: ellipsis; }
    .netflix-card .netflix-body { flex-wrap: wrap; gap: 8px; }
    .netflix-card .netflix-title { flex: 1 1 100%; }

    .chapter-row { display: flex; align-items: center; justify-content: space-between; gap: 12px; padding: 12px 16px; background: #f8fafc; border: 1px solid var(--border); margin-bottom: 6px; }
    .chapter-row:hover { background: #f1f5f9; }
    .chapter-left { display: flex; align-items: center; gap: 12px; min-width: 0; }
    .chapter-left label { cursor: pointer; font-weight: 600; font-size: 0.92rem; color: #1e293b; white-space: nowrap; overflow: hidden; text-overflow: ellipsis; }

    .modal-backdrop { position: fixed; inset: 0; z-index: 100; background: rgba(15,23,42,0.75); backdrop-filter: blur(4px); display: flex; align-items: center; justify-content: center; padding: 20px; }
    .modal-box { background: #ffffff; border: 1px solid var(--border); max-width: 920px; width: 100%; max-height: 90vh; overflow: hidden; display: flex; flex-direction: column; box-shadow: 0 25px 50px -12px rgba(0,0,0,0.25); }
    .modal-head { padding: 16px 20px; border-bottom: 1px solid var(--border); display: flex; justify-content: space-between; align-items: center; gap: 12px; background: #f8fafc; }
    .modal-head::before, .access-heading::before { content: "Syndra"; display: block; flex: 0 0 auto; width: auto; height: auto; padding: 0; color: var(--text); font-family: Inter, Roboto, sans-serif; font-size: 1rem; font-weight: 700; letter-spacing: -0.04em; line-height: 1.2; white-space: nowrap; }
    .modal-head > strong { flex: 1; min-width: 0; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
    .access-heading h2 { flex: 1; min-width: 0; }
    .modal-body { padding: 20px; overflow: auto; text-align: center; background: #0f172a; }
    .modal-body img { max-width: 100%; max-height: 70vh; }
    .support-dialog, .access-dialog { width: 100%; background: var(--bg-card); border: 1px solid var(--border); box-shadow: 0 25px 50px -12px rgba(0,0,0,0.35); }
    .support-dialog { max-width: 900px; max-height: 92vh; overflow-y: auto; padding: 26px; }
    .limit-dialog { max-width: 560px; }
    .limit-steps { margin: 14px 0 0; padding-left: 20px; color: var(--muted); font-size: 0.88rem; }
    .limit-steps li { padding: 3px 0; }
    .support-heading { display: flex; align-items: center; gap: 14px; }
    .support-symbol { width: 48px; height: 48px; flex: 0 0 auto; display: grid; place-items: center; color: var(--primary); background: rgba(37,99,235,0.09); border: 1px solid rgba(37,99,235,0.18); border-radius: 14px; }
    .support-symbol svg { width: 27px; height: 27px; }
    .support-eyebrow { color: var(--primary); font-size: 0.72rem; font-weight: 800; letter-spacing: 0.12em; text-transform: uppercase; }
    .support-title { margin-top: 2px; color: var(--text); font-size: 1.45rem; line-height: 1.2; }
    .support-intro { margin: 16px 0 20px; color: var(--muted); }
    .plan-table-wrap { overflow-x: auto; border: 1px solid var(--border); }
    .plan-table { width: 100%; min-width: 590px; border-collapse: collapse; text-align: left; }
    .plan-table th, .plan-table td { padding: 11px 14px; border-bottom: 1px solid var(--border); }
    .plan-table th { background: #f8fafc; color: var(--text); font-size: 0.84rem; }
    .plan-table td { color: var(--muted); font-size: 0.86rem; }
    .plan-table tr:last-child td { border-bottom: 0; }
    .plan-table th:last-child, .plan-table td:last-child { color: var(--primary); font-weight: 700; }
    .plan-price { color: var(--primary); font-size: 0.78rem; font-weight: 700; }
    .support-payment { display: flex; align-items: center; gap: 16px; margin-top: 18px; padding: 16px; background: rgba(37,99,235,0.05); border: 1px solid rgba(37,99,235,0.14); }
    .pix-qr { width: 112px; height: 112px; flex: 0 0 auto; padding: 7px; background: #fff; border: 1px solid var(--border); }
    .pix-qr img { display: block; width: 100%; height: 100%; }
    .pix-copy { color: var(--muted); font-size: 0.88rem; }
    .pix-email { display: inline-block; margin: 4px 0; color: var(--text); font-weight: 800; }
    .support-ack { display: flex; align-items: center; gap: 9px; margin-top: 16px; color: var(--muted); font-size: 0.86rem; cursor: pointer; }
    .support-ack input { width: 17px; height: 17px; accent-color: var(--primary); }
    .support-actions { display: flex; justify-content: flex-end; gap: 9px; margin-top: 14px; }
    .access-dialog { max-width: 440px; padding: 22px; }
    .access-heading { display: flex; align-items: center; justify-content: space-between; gap: 12px; margin-bottom: 16px; }
    .access-heading h2 { color: var(--text); font-size: 1.12rem; }
    .access-close { width: 34px; height: 34px; color: var(--muted); background: transparent; font-size: 1.55rem; line-height: 1; }
    .access-close:hover { color: var(--text); background: var(--bg); }
    .api-settings-dialog { width: min(100%, 540px); max-width: 540px; }
    .api-settings-art { display: block; width: 74px; height: 74px; margin: 0 auto 12px; color: var(--primary); }
    .api-settings-copy { margin-bottom: 18px; color: var(--muted); font-size: 0.88rem; line-height: 1.65; }
    .api-settings-copy strong { color: var(--text); }
    .api-settings-form { display: flex; flex-direction: column; gap: 9px; }
    .api-settings-form .search-input { width: 100%; min-width: 0; }
    .api-settings-help { color: var(--muted); font-size: 0.78rem; line-height: 1.5; }
    .api-connection-status { display: flex; align-items: center; gap: 8px; min-height: 24px; color: var(--muted); font-size: 0.84rem; }
    .api-status-dot { width: 10px; height: 10px; flex: 0 0 auto; border-radius: 50%; background: var(--danger); box-shadow: 0 0 0 3px rgba(220, 38, 38, 0.1); }
    .api-status-dot.online { background: var(--success); box-shadow: 0 0 0 3px rgba(5, 150, 105, 0.12); }
    .api-settings-feedback { min-height: 1.2em; color: var(--danger); font-size: 0.82rem; }
    .api-settings-actions { display: flex; justify-content: flex-end; gap: 8px; flex-wrap: wrap; margin-top: 6px; }
    .api-settings-feedback.online { color: var(--success); }
    .access-guide { margin-bottom: 16px; color: var(--muted); font-size: 0.84rem; }
    .access-guide .support-payment { align-items: flex-start; gap: 10px; margin-top: 10px; padding: 10px; }
    .access-guide .pix-qr { width: 82px; height: 82px; padding: 5px; }
    .access-guide .pix-copy { min-width: 0; font-size: 0.8rem; }
    .access-guide .limit-steps { margin-top: 4px; padding-left: 17px; font-size: 0.78rem; }
    .token-form { display: flex; flex-direction: column; gap: 10px; }
    .token-form .search-input { width: 100%; min-width: 0; }
    .token-feedback { min-height: 1.3em; color: var(--danger); font-size: 0.85rem; }
    .access-success { display: flex; align-items: center; gap: 12px; color: var(--success); font-weight: 750; }
    .access-success-icon { width: 42px; height: 42px; flex: 0 0 auto; }
    .access-success-icon circle { stroke-dasharray: 100; stroke-dashoffset: 100; animation: token-circle 0.45s ease forwards; }
    .access-success-icon path { stroke-dasharray: 30; stroke-dashoffset: 30; animation: token-check 0.35s 0.35s ease forwards; }
    @keyframes token-circle { to { stroke-dashoffset: 0; } }
    @keyframes token-check { to { stroke-dashoffset: 0; } }
    @media (max-width: 560px) {
      .support-dialog { padding: 18px; }
      .support-payment { align-items: flex-start; flex-wrap: wrap; }
      .pix-email { overflow-wrap: anywhere; }
      .support-actions { flex-wrap: wrap; }
    }
    @media (max-width: 420px) {
      .modal-head::before, .access-heading::before { font-size: 0.9rem; }
    }

    .task-card { background: var(--bg-card); border: 1px solid var(--border); padding: 18px; margin-bottom: 14px; }
    .task-top { display: flex; justify-content: space-between; align-items: center; gap: 10px; flex-wrap: wrap; }
    .progress-bar { width: 100%; height: 8px; background: #e2e8f0; overflow: hidden; margin: 12px 0; }
    .progress-fill { height: 100%; background: linear-gradient(90deg, var(--primary), var(--accent)); transition: width 0.3s; }
    .status-pill { padding: 3px 10px; border-radius: 99px; font-size: 0.75rem; font-weight: 700; text-transform: uppercase; }
    .st-running, .st-queued { background: #dbeafe; color: #1d4ed8; }
    .st-completed { background: #d1fae5; color: #047857; }
    .st-error { background: #fee2e2; color: #b91c1c; }

    .empty-state { text-align: center; padding: 56px 20px; color: var(--muted); background: var(--bg-card); border: 1px dashed var(--border); }
    .shelf-gate { margin: 8px 0 24px; }
    .backup-tools { display: flex; align-items: center; justify-content: space-between; gap: 14px; flex-wrap: wrap; margin: 0 0 22px; padding: 14px 16px; background: var(--bg-card); border: 1px solid var(--border); }
    .backup-tools-copy { min-width: 180px; }
    .backup-tools-copy strong { color: var(--text); font-size: 0.92rem; }
    .backup-tools-copy .card-meta { margin-top: 2px; }
    .backup-import-label { display: inline-flex; align-items: center; gap: 6px; }
    .backup-import-label svg, .backup-export-button svg { width: 16px; height: 16px; }
    .shelf-filters { display: flex; flex-wrap: wrap; gap: 8px; margin: 0 0 16px; }
    .shelf-filter.active { background: var(--primary); border-color: var(--primary); color: #fff; }
    .shelf-collections-grid { display: grid; grid-template-columns: repeat(auto-fill, minmax(190px, 1fr)); gap: 12px; }
    .shelf-collection-card { display: flex; justify-content: space-between; align-items: center; gap: 10px; padding: 12px; background: var(--bg-card); border: 1px solid var(--border); }
    .shelf-collection-card.active { border-color: var(--primary); }
    .shelf-collection-info { min-width: 0; }
    .shelf-collection-name { display: block; width: 100%; padding: 0; overflow: hidden; color: var(--text); background: transparent; text-align: left; text-overflow: ellipsis; white-space: nowrap; font-weight: 700; }
    .shelf-collection-actions { display: flex; align-items: center; gap: 6px; flex-shrink: 0; }
    .shelf-items-grid { margin-bottom: 24px; }
    .shelf-item-type { position: absolute; top: 10px; left: 10px; padding: 3px 8px; color: #fff; background: rgba(15,23,42,0.82); font-size: 0.72rem; font-weight: 700; }
    .shelf-item-actions { display: flex; flex-wrap: wrap; gap: 6px; margin-top: 8px; }
    .shelf-item-actions .btn { flex: 1 1 auto; }
    .toast { position: fixed; bottom: 24px; right: 24px; z-index: 200; background: #0f172a; color: #fff; padding: 14px 20px; border-left: 4px solid var(--primary); font-size: 0.9rem; font-weight: 600; }
    .icon-svg { width: 16px; height: 16px; display: inline-block; vertical-align: -3px; flex-shrink: 0; }

    :root[data-theme="dark"] {
      color-scheme: dark;
      --bg: #0b1120;
      --bg-card: #111827;
      --border: #293548;
      --text: #e5e7eb;
      --muted: #9ca3af;
      --primary: #60a5fa;
      --primary-hover: #93c5fd;
      --accent: #a78bfa;
      --success: #34d399;
      --danger: #f87171;
    }
    [data-theme="dark"] .navbar { background: rgba(11,17,32,0.92); }
    [data-theme="dark"] .connection-status.online { color: #6ee7b7; background: #064e3b; border-color: #065f46; }
    [data-theme="dark"] .connection-status.checking { color: #fcd34d; background: #451a03; border-color: #78350f; }
    [data-theme="dark"] .connection-status.offline { color: #fca5a5; background: #450a0a; border-color: #7f1d1d; }
    [data-theme="dark"] .brand,
    [data-theme="dark"] .section-header h2,
    [data-theme="dark"] .card-title,
    [data-theme="dark"] .dcard-title,
    [data-theme="dark"] .hero-title,
    [data-theme="dark"] .meta-item-val,
    [data-theme="dark"] .netflix-title,
    [data-theme="dark"] .chapter-left label { color: var(--text); }
    [data-theme="dark"] .site-footer { background: linear-gradient(135deg, #111827, #0f172a); }
    [data-theme="dark"] .dcard-desc,
    [data-theme="dark"] .synopsis { color: #cbd5e1; }
    [data-theme="dark"] .search-input,
    [data-theme="dark"] .select-input { background: #0f172a; color: var(--text); border-color: var(--border); }
    [data-theme="dark"] .search-input:focus { background: #111827; }
    [data-theme="dark"] .btn-secondary { background: #1e293b; border-color: #334155; color: #e2e8f0; }
    [data-theme="dark"] .btn-secondary:hover { background: #334155; }
    [data-theme="dark"] .badge-count { background: #1e3a5f; color: #bfdbfe; }
    [data-theme="dark"] .card-thumb,
    [data-theme="dark"] .netflix-thumb { background: #1e293b; }
    [data-theme="dark"] .pill { background: #1e293b; border-color: #334155; color: #cbd5e1; }
    [data-theme="dark"] .hero-banner-overlay { background: linear-gradient(180deg, rgba(11,17,32,0.12) 0%, rgba(17,24,39,0.88) 70%, #111827 100%); }
    [data-theme="dark"] .meta-grid { background: #0f172a; }
    [data-theme="dark"] .netflix-card,
    [data-theme="dark"] .netflix-body { background: var(--bg-card); }
    [data-theme="dark"] .chapter-row { background: #0f172a; }
    [data-theme="dark"] .chapter-row:hover { background: #172033; }
    [data-theme="dark"] .modal-box { background: var(--bg-card); }
    [data-theme="dark"] .modal-head { background: #0f172a; }
    [data-theme="dark"] .support-dialog,
    [data-theme="dark"] .access-dialog { background: var(--bg-card); }
    [data-theme="dark"] .plan-table th { background: #0f172a; }
    [data-theme="dark"] .support-payment { background: rgba(37,99,235,0.1); }
    [data-theme="dark"] .modal-body[style] { background: #0f172a !important; }
    [data-theme="dark"] .netflix-thumb[style] { background: #1e293b !important; }
    [data-theme="dark"] .progress-bar { background: #1e293b; }
    [data-theme="dark"] .st-running,
    [data-theme="dark"] .st-queued { background: #1e3a5f; color: #bfdbfe; }
    [data-theme="dark"] .st-completed { background: #064e3b; color: #a7f3d0; }
    [data-theme="dark"] .st-error { background: #7f1d1d; color: #fecaca; }

    :root { --radius: 14px; }
    html { scroll-padding-top: 96px; }
    .navbar { padding: 14px clamp(16px, 2.6vw, 32px); }
    .brand, .section-header h2, .card-title, .dcard-title, .hero-title, .reader-title,
    .anime-adaptation-title, .meta-item-val, .netflix-title { overflow-wrap: anywhere; }
    .tab-btn { min-height: 42px; white-space: nowrap; }
    .container { width: 100%; padding: clamp(20px, 3vw, 32px) clamp(14px, 2.4vw, 24px); }
    .grid { grid-template-columns: repeat(auto-fill, minmax(min(100%, 210px), 1fr)); }
    .btn, .card, .dcard, .hero-carousel, .hero-panel, .chapters-panel, .anime-adaptation,
    .search-box, .modal-box, .support-dialog, .access-dialog, .task-card, .site-footer,
    .shelf-collection-card, .empty-state, .netflix-card, .chapter-row {
      border-radius: var(--radius);
    }
    .card, .netflix-card { overflow: hidden; }
    .btn:focus-visible, .tab-btn:focus-visible, .theme-toggle:focus-visible,
    input:focus-visible, select:focus-visible, a:focus-visible {
      outline: 3px solid var(--primary);
      outline-offset: 2px;
    }
    .toast { max-width: min(520px, calc(100vw - 32px)); overflow-wrap: anywhere; }

    @media (max-width: 1000px) {
      .navbar { gap: 8px 14px; }
      .nav-tabs { order: 2; flex: 1 1 100%; justify-content: center; }
      #theme-toggle { order: 1; margin-left: auto; }
    }

    @media (max-width: 720px) {
      .navbar {
        padding: max(10px, env(safe-area-inset-top)) max(14px, env(safe-area-inset-right)) 10px max(14px, env(safe-area-inset-left));
      }
      .nav-tabs {
        justify-content: flex-start;
        flex-wrap: nowrap;
        overflow-x: auto;
        overscroll-behavior-x: contain;
        scrollbar-width: none;
        scroll-snap-type: x proximity;
      }
      .nav-tabs::-webkit-scrollbar { display: none; }
      .tab-btn { flex: 0 0 auto; min-height: 44px; padding: 8px 11px; font-size: 0.84rem; scroll-snap-align: start; }
      .btn-sm { min-height: 40px; }
      .container { padding: 20px 14px; }
      .section-header { align-items: flex-start; }
      .section-header h2 { font-size: 1.2rem; }
      .section-header > div, .section-header > button { max-width: 100%; }
      .grid { grid-template-columns: repeat(auto-fill, minmax(min(100%, 150px), 1fr)); gap: 14px; }
      .search-box { padding: 14px; gap: 9px; }
      .search-input { flex: 1 1 100%; width: 100%; min-width: 0; }
      .select-input { flex: 1 1 0; min-width: 0; max-width: 100%; }
      #search-btn { flex: 0 0 auto; min-height: 44px; }
      .dcard { min-width: 0; gap: 12px; padding: 12px; }
      .dcard-cover { width: 92px; }
      .search-launch-card { align-items: flex-start; }
      .search-launch-card .dcard-cover { width: 112px; }
      .hero-content { padding: 22px; gap: 18px; }
      .hero-cover-wrap { width: min(36vw, 170px); }
      .hero-info { flex: 1 1 200px; min-width: 0; }
      .hero-title { font-size: clamp(1.5rem, 5vw, 2rem); }
      .meta-grid { grid-template-columns: repeat(auto-fit, minmax(min(100%, 150px), 1fr)); padding: 16px; }
      .chapters-panel { padding: 18px; }
      .chapter-row { flex-wrap: wrap; align-items: flex-start; padding: 12px; }
      .chapter-left { flex: 1 1 100%; }
      .chapter-card-actions { width: 100%; justify-content: flex-start; }
      .reader-toolbar { align-items: flex-start; padding: 12px; }
      .reader-toolbar-actions { width: 100%; }
      .reader-toolbar-actions .btn { flex: 1 1 auto; }
      .modal-backdrop {
        padding: max(12px, env(safe-area-inset-top)) max(12px, env(safe-area-inset-right)) max(12px, env(safe-area-inset-bottom)) max(12px, env(safe-area-inset-left));
      }
      .modal-box { max-height: calc(100vh - 24px); max-height: calc(100dvh - 24px); }
      .modal-head, .modal-body { padding: 14px; }
      .support-dialog, .access-dialog { max-height: calc(100vh - 24px); max-height: calc(100dvh - 24px); overflow-y: auto; }
      .site-footer { padding: 18px; }
      .site-footer-contact { min-width: 0; }
      .site-footer-contact a { overflow-wrap: anywhere; }
      .toast {
        left: max(12px, env(safe-area-inset-left));
        right: max(12px, env(safe-area-inset-right));
        bottom: 12px;
        max-width: none;
        padding: 12px 14px;
      }
      .toast { bottom: max(12px, env(safe-area-inset-bottom)); }
      .card-body > .btn { width: 100%; white-space: normal; }
    }

    @media (max-width: 480px) {
      .navbar { padding: 9px 10px; }
      .brand { font-size: 1.2rem; }
      .tab-btn { padding: 8px 9px; font-size: 0.78rem; }
      .container { padding: 16px 12px; }
      .section-header { margin: 22px 0 12px; }
      .section-header h2 { font-size: 1.08rem; }
      .grid { grid-template-columns: repeat(auto-fill, minmax(min(100%, 138px), 1fr)); gap: 10px; }
      .card-body { padding: 10px; }
      .card-title { font-size: 0.9rem; }
      .dcard { gap: 10px; padding: 10px; }
      .dcard-cover { width: 76px; }
      .dcard-info { gap: 6px; }
      .dcard-desc { -webkit-line-clamp: 2; font-size: 0.8rem; }
      .search-launch-card { min-height: 0; }
      .search-launch-card .dcard-cover { width: 88px; }
      .search-launch-card .dcard-title { font-size: 1.15rem; }
      .search-launch-card .dcard-desc { -webkit-line-clamp: 2; font-size: 0.82rem; }
      .hero-carousel { height: 340px; }
      .hc-content { padding: 20px 38px 38px; gap: 10px; }
      .hc-title { font-size: 1.25rem; }
      .hc-desc { -webkit-line-clamp: 2; font-size: 0.84rem; }
      .hc-arrow { width: 32px; height: 44px; }
      .hero-content { padding: 16px; gap: 14px; }
      .hero-cover-wrap { width: min(38vw, 128px); }
      .hero-info { flex-basis: 100%; }
      .hero-title { font-size: 1.45rem; }
      .hero-actions .btn { flex: 1 1 auto; }
      .synopsis { max-height: 150px; font-size: 0.9rem; }
      .meta-grid { grid-template-columns: repeat(2, minmax(0, 1fr)); gap: 10px; padding: 12px; }
      .meta-item-val { font-size: 0.82rem; }
      .chapters-panel { padding: 14px; }
      .chapters-toolbar { align-items: stretch; }
      .toolbar-group { width: 100%; }
      .toolbar-group .btn { flex: 1 1 auto; }
      .reader-title { font-size: 0.98rem; }
      .reader-shortcut-hint { display: none; }
      .reader-controls { gap: 8px; }
      .reader-controls .btn { flex: 1 1 auto; }
      .modal-head::before, .access-heading::before { font-size: 0.84rem; }
      .modal-head { gap: 8px; }
      .support-dialog { padding: 16px; }
      .support-title { font-size: 1.25rem; }
      .plan-table th, .plan-table td { padding: 9px 10px; }
      .backup-tools { align-items: stretch; padding: 12px; }
      .backup-tools .toolbar-group { flex-wrap: wrap; }
      .backup-tools .btn, .backup-import-label { flex: 1 1 auto; }
      .shelf-filters .btn { flex: 1 1 auto; }
      .site-footer { gap: 14px; padding: 16px; }
      .site-footer-contact { display: grid; gap: 6px; }
    }

    @media (max-width: 360px) {
      .tab-btn { padding: 8px 7px; font-size: 0.74rem; }
      .tab-btn .badge-count { padding: 1px 5px; }
      .container { padding-right: 10px; padding-left: 10px; }
      .dcard-cover { width: 66px; }
      .search-launch-card .dcard-cover { width: 76px; }
      .chapter-card-actions .btn { padding-right: 8px; padding-left: 8px; font-size: 0.76rem; }
      .meta-grid { grid-template-columns: minmax(0, 1fr); }
    }

    @media (prefers-reduced-motion: reduce) {
      *, *::before, *::after { scroll-behavior: auto !important; animation-duration: 0.01ms !important; animation-iteration-count: 1 !important; transition-duration: 0.01ms !important; }
    }
    .error-panel {
      position: relative;
      grid-column: 1 / -1;
      display: grid;
      grid-template-columns: minmax(110px, 190px) minmax(0, 1fr);
      align-items: center;
      gap: clamp(16px, 4vw, 30px);
      width: 100%;
      padding: clamp(18px, 4vw, 30px);
      text-align: left;
      color: var(--text);
      background: radial-gradient(circle at 12% 18%, rgba(96, 125, 255, 0.1), transparent 38%), var(--bg-card);
      border: 1px solid var(--border);
      border-radius: 20px;
      box-shadow: 0 12px 32px rgba(15, 23, 42, 0.06);
    }
    .error-panel-art { width: min(100%, 190px); margin: 0 auto; }
    .error-panel-content { min-width: 0; }
    .error-panel-kicker { color: var(--primary); font-size: 0.7rem; font-weight: 850; letter-spacing: 0.14em; text-transform: uppercase; }
    .error-panel h3 { margin: 5px 0 8px; color: var(--text); font-size: clamp(1.05rem, 2.5vw, 1.35rem); line-height: 1.25; }
    .error-panel p { color: var(--muted); line-height: 1.6; overflow-wrap: anywhere; }
    .error-panel-actions { display: flex; flex-wrap: wrap; align-items: center; gap: 8px; margin-top: 16px; }
    .error-panel-details { margin-top: 12px; color: var(--muted); font-size: 0.8rem; }
    .error-panel-details summary { width: fit-content; cursor: pointer; }
    .error-panel-details code { display: block; margin-top: 6px; padding: 8px 10px; white-space: pre-wrap; overflow-wrap: anywhere; background: var(--bg); border: 1px solid var(--border); }
    .error-panel-compact { grid-template-columns: 76px minmax(0, 1fr); gap: 14px; padding: 14px 16px; border-radius: 16px; box-shadow: none; }
    .error-panel-compact .error-panel-art { width: 72px; }
    .error-panel-compact h3 { font-size: 1rem; }
    .error-panel-compact .error-panel-actions { margin-top: 10px; }
    .error-panel-dismiss { position: absolute; top: 10px; right: 10px; width: 34px; height: 34px; display: grid; place-items: center; color: var(--muted); background: transparent; border-radius: 50%; font-size: 1.25rem; }
    .search-empty strong { display: block; margin-top: 6px; color: var(--text); font-size: 1.05rem; }
    .search-empty p { max-width: 430px; margin: 4px auto 0; color: var(--muted); line-height: 1.6; }
    .empty-illustration { width: min(100%, 145px); margin: 0 auto; }
    #global-error-host:not(.hidden) { position: relative; margin-bottom: 20px; }
    #global-error-host .error-panel { padding-right: 52px; }
    #global-error-host .error-panel-dismiss { position: absolute; }
    #reader-status.reader-error-host { padding: 0; }
    .reader-error-host .error-panel { margin: 12px 0; }
    [data-theme="dark"] .error-panel { background: radial-gradient(circle at 12% 18%, rgba(96, 125, 255, 0.12), transparent 38%), var(--bg-card); }
    [data-theme="dark"] .error-panel-details code { background: #0f172a; }
    @media (max-width: 560px) {
      .error-panel { grid-template-columns: minmax(0, 1fr); gap: 12px; text-align: center; }
      .error-panel-art { width: 120px; }
      .error-panel-actions { justify-content: center; }
      .error-panel-compact { grid-template-columns: 54px minmax(0, 1fr); text-align: left; gap: 10px; }
      .error-panel-compact .error-panel-art { width: 52px; }
      .error-panel-compact .error-panel-actions { justify-content: flex-start; }
    }
    @media (max-width: 380px) {
      .error-panel-compact { grid-template-columns: minmax(0, 1fr); text-align: center; }
      .error-panel-compact .error-panel-art { width: 72px; }
    }
  </style>
</head>
<body>
  <nav class="navbar">
    <div class="brand-group">
      <div class="brand" onclick="goHome()" title="Início" style="font-family: Inter, Roboto, sans-serif; font-weight: 700; letter-spacing: -0.04em;">Syndra</div>
      <button id="access-status" class="access-status" type="button" onclick="openAccessModal()" aria-label="Inserir token" title="Inserir token">
        <svg id="access-status-icon" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><circle cx="12" cy="12" r="9"/><path d="m5.6 18.4 12.8-12.8"/></svg>
      </button>
      <button id="access-logout" class="access-logout hidden" type="button" onclick="logoutAccess()" aria-label="Sair do acesso validado" title="Sair">
        <svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M10 17l5-5-5-5M15 12H3"/><path d="M14 3h6a1 1 0 0 1 1 1v16a1 1 0 0 1-1 1h-6"/></svg>
      </button>
      <button id="connection-status" class="connection-status checking" type="button" onclick="checkApiConnection()" aria-live="polite" title="Verificando a conexão">
        <span class="connection-status-dot" aria-hidden="true"></span>
        <span id="connection-status-label">Verificando...</span>
      </button>
      <button id="api-settings-button" class="api-settings-button" type="button" onclick="openApiSettings()" aria-label="Configurar endereço da API" title="Configurar endereço da API">
        <svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M20 7v5h-5"/><path d="M4.6 9a8 8 0 0 1 13.1-3L20 7"/><path d="M4 17v-5h5"/><path d="M19.4 15a8 8 0 0 1-13.1 3L4 17"/></svg>
        <span id="api-nav-status-dot" class="api-nav-dot" aria-hidden="true"></span>
      </button>
    </div>
    <div class="nav-tabs">
      <button class="tab-btn active" data-tab="tab-home" onclick="goHome()"><svg class="icon-svg" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2"><path d="m3 9 9-7 9 7v11a2 2 0 0 1-2 2H5a2 2 0 0 1-2-2z"/><polyline points="9 22 9 12 15 12 15 22"/></svg> Início</button>
      <button class="tab-btn" data-tab="tab-search" onclick="switchTab('tab-search')"><svg class="icon-svg" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="M12 6.5c-2.2-1.6-5.3-2-8-1.1v12.7c2.7-.9 5.8-.5 8 1.1m0-12.7c2.2-1.6 5.3-2 8-1.1v12.7c-2.7-.9-5.8-.5-8 1.1m0-12.7v12.7"/></svg> Mangás</button>
      <button class="tab-btn" id="anime-nav-button" data-tab="tab-anime" onclick="openAnimeTab()"><svg class="icon-svg" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2"><rect x="3" y="5" width="18" height="14" rx="2"/><path d="m10 9 5 3-5 3V9Z"/></svg> Animes</button>
      <button class="tab-btn" data-tab="tab-downloads" onclick="switchTab('tab-downloads')"><svg class="icon-svg" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2"><path d="M21 15v4a2 2 0 0 1-2 2H5a2 2 0 0 1-2-2v-4"/><polyline points="7 10 12 15 17 10"/><line x1="12" y1="15" x2="12" y2="3"/></svg> Downloads <span id="tasks-badge" class="badge-count">0</span></button>
      <button class="tab-btn" data-tab="tab-library" onclick="switchTab('tab-library'); loadLibrary();"><svg class="icon-svg" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2"><path d="M4 19.5v-15A2.5 2.5 0 0 1 6.5 2H20v20H6.5a2.5 2.5 0 0 1 0-5H20"/></svg> Biblioteca</button>
    </div>
    <button id="theme-toggle" class="theme-toggle" type="button" onclick="toggleTheme()" aria-label="Tema claro ativo; alternar para tema escuro" title="Tema claro">
      <svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><circle cx="12" cy="12" r="4"/><path d="M12 2v2m0 16v2M4.93 4.93l1.42 1.42m11.3 11.3 1.42 1.42M2 12h2m16 0h2M4.93 19.07l1.42-1.42m11.3-11.3 1.42-1.42"/></svg>
    </button>
  </nav>

  <main class="container">
    <div id="global-error-host" class="hidden" aria-live="polite"></div>
    <section id="tab-home">
      <div id="hero-carousel" class="hero-carousel" onmouseenter="heroPause(true)" onmouseleave="heroPause(false)">
        <div class="hc-skeleton">Carregando destaques...</div>
      </div>

      <div id="home-history-block" class="hidden">
        <div class="section-header">
          <h2>Últimos vistos</h2>
          <button id="clear-history-btn" class="btn btn-secondary btn-sm" onclick="clearHistory()">Limpar histórico</button>
        </div>
        <div id="home-history-grid"></div>
      </div>

      <div id="recent-chapters-block" class="hidden">
        <div class="section-header">
          <h2>Continue de onde parou</h2>
        </div>
        <div id="recent-chapters-grid"></div>
      </div>

      <div id="home-recommendations-block" class="personalized-recommendations hidden">
        <div class="section-header">
          <div>
            <h2>Recomendados para você</h2>
            <div class="card-meta">Mangás e animes alinhados ao que você acompanha</div>
          </div>
        </div>
        <div id="home-recommendations-status" class="feed-status" role="status"></div>
        <div id="home-recommendations-grid" class="discover-grid"></div>
      </div>

      <div id="home-library-section" style="margin-top: 36px;">
        <div class="section-header">
          <h2>Biblioteca (Offline)</h2>
          <div style="display:flex;gap:8px;flex-wrap:wrap;">
            <button class="btn btn-secondary btn-sm prepare-offline-btn" onclick="prepareOfflineLibrary()">Preparar para offline</button>
            <button class="btn btn-secondary btn-sm" onclick="loadHomeLibrary()">Atualizar</button>
          </div>
        </div>
        <div id="home-library-grid" class="grid"></div>
      </div>

      <div class="section-header">
        <h2>Descobrir · Mangás e Animes</h2>
        <button class="btn btn-secondary btn-sm" onclick="reloadDiscover()">Recarregar</button>
      </div>
      <div id="discover-grid" class="discover-grid"></div>
      <div id="feed-status" class="feed-status"></div>
      <div id="feed-sentinel" style="height:1px;"></div>
    </section>
    <section id="tab-search" class="hidden">
      <form id="search-form" class="search-box" onsubmit="doSearch(event)">
        <input id="search-input" class="search-input" type="text" placeholder="Digite o nome do mangá, manhwa ou obra..." oninput="searchInputChanged()" />
        <select id="genre-select" class="select-input" aria-label="Filtrar por gênero" onchange="searchGenreChanged()">
          <option value="">Todos os gêneros</option>
          <option value="aventura">Aventura</option>
          <option value="acao">Ação</option>
          <option value="boys-love">Boys' Love</option>
          <option value="comedia">Comédia</option>
          <option value="crime">Crime</option>
          <option value="drama">Drama</option>
          <option value="ecchi">Ecchi</option>
          <option value="esportes">Esportes</option>
          <option value="fantasia">Fantasia</option>
          <option value="ficcao-cientifica">Ficção Científica</option>
          <option value="mahou-shoujo">Garotas Mágicas</option>
          <option value="girls-love">Girls' Love</option>
          <option value="hentai">Hentai</option>
          <option value="historico">Histórico</option>
          <option value="isekai">Isekai</option>
          <option value="mecha">Mecha</option>
          <option value="misterio">Mistério</option>
          <option value="medico">Médico</option>
          <option value="musica">Música</option>
          <option value="psicologico">Psicológico</option>
          <option value="romance">Romance</option>
          <option value="slice-of-life">Slice of Life</option>
          <option value="sobrenatural">Sobrenatural</option>
          <option value="super-herois">Super-heróis</option>
          <option value="suspense">Suspense</option>
          <option value="terror">Terror</option>
          <option value="tragedia">Tragédia</option>
        </select>
        <button id="search-btn" class="btn" type="submit">Pesquisar</button>
      </form>

      <div id="search-landing">
        <div class="section-header">
          <div>
            <h2>Lançamentos</h2>
            <div class="card-meta">Obras recém-atualizadas</div>
          </div>
        </div>
        <div id="search-launches-list" class="search-launches"></div>
        <div id="search-launches-status" class="feed-status"></div>
        <div id="search-launches-sentinel" style="height:1px;"></div>
        <div id="manga-recommendations-block" class="personalized-recommendations hidden">
          <div class="section-header">
            <div>
              <h2>Mangás para você</h2>
              <div class="card-meta">Sugestões com base nos mangás que você lê e favorita</div>
            </div>
          </div>
          <div id="manga-recommendations-status" class="feed-status" role="status"></div>
          <div id="manga-recommendations-grid" class="discover-grid"></div>
        </div>
      </div>

      <div id="results-wrapper" class="hidden">
        <div class="section-header">
          <h2 id="results-title">Resultados</h2>
          <span id="results-count" style="color: var(--muted); font-size: 0.9rem;"></span>
        </div>
        <div id="results-grid" class="grid"></div>
        <div id="genre-more-wrap" class="hidden" style="text-align:center; margin-top:18px;">
          <button id="genre-more-btn" class="btn btn-secondary" onclick="loadGenreSearchPage()">Carregar mais</button>
          <div id="genre-more-status" class="card-meta" style="margin-top:8px;"></div>
        </div>
      </div>

      <div id="search-empty" class="empty-state hidden" style="margin-top: 22px;">
        Pesquise por uma obra acima para começar!
      </div>

      <div id="details-wrapper" class="hidden">
        <div style="margin-top: 16px;">
          <button id="details-back-btn" class="btn btn-secondary btn-sm" onclick="backToResults()">← Voltar</button>
        </div>
        <div id="details-content"></div>
      </div>

    </section>

    
    <section id="tab-anime" class="hidden">
      <div id="anime-catalog-view">
        <div class="section-header">
          <div>
            <h2>Animes</h2>
            <div class="card-meta">Descubra séries, veja sinopses, trailers e guias de episódios.</div>
          </div>
        </div>
        <form id="anime-search-form" class="anime-catalog-toolbar" onsubmit="searchAnimeCatalog(event)">
          <input id="anime-search-input" class="search-input" type="search" maxlength="120" placeholder="Pesquisar anime por título..." autocomplete="off" oninput="animeSearchInputChanged()" />
          <select id="anime-genre-select" class="select-input" aria-label="Filtrar animes por gênero" onchange="changeAnimeGenre()">
            <option value="">Todos os gêneros</option>
          </select>
          <button class="btn" type="submit">Pesquisar</button>
        </form>
        <div id="anime-genres-status" class="card-meta anime-genres-status" role="status"></div>
        <div id="anime-recommendations-block" class="personalized-recommendations hidden">
          <div class="section-header">
            <div>
              <h2>Animes para você</h2>
              <div class="card-meta">Também consideramos os gêneros dos mangás que você acompanha</div>
            </div>
          </div>
          <div id="anime-recommendations-status" class="feed-status" role="status"></div>
          <div id="anime-recommendations-grid" class="discover-grid"></div>
        </div>
        <div id="anime-catalog-status" class="feed-status" aria-live="polite"></div>
        <div id="anime-catalog-grid" class="anime-catalog-grid"></div>
        <div id="anime-catalog-sentinel" style="height:1px;"></div>
        <div id="anime-catalog-more-wrap" class="hidden" style="text-align:center;margin-top:18px;">
          <button class="btn btn-secondary" type="button" onclick="loadMoreAnimeCatalog()">Carregar mais</button>
        </div>
      </div>
      <div id="anime-details-view" class="hidden">
        <button class="btn btn-secondary btn-sm" type="button" onclick="closeAnimeDetails()">← Voltar aos animes</button>
        <div id="anime-detail-content"></div>
        <div id="anime-detail-player-wrap" class="anime-detail-player-wrap hidden"></div>
        <section class="anime-episodes-panel">
          <div class="section-header">
            <div>
              <h2 id="anime-episodes-heading">Episódios</h2>
              <div id="anime-episodes-status" class="card-meta"></div>
            </div>
          </div>
          <div id="anime-episode-toolbar" class="anime-episode-toolbar hidden">
            <label for="anime-audio-select" class="card-meta">Áudio:</label>
            <select id="anime-audio-select" class="select-input" onchange="changeAnimeAudio()">
              <option value="sub">Legendado</option>
              <option value="dub">Dublado</option>
            </select>
            <button class="btn btn-secondary btn-sm" type="button" onclick="openAnimeEpisodeInNewTab()">Abrir em nova aba</button>
            <button class="btn btn-secondary btn-sm" type="button" onclick="reloadAnimeEpisodeIframe()">Recarregar player</button>
          </div>
          <div id="anime-episode-player-status" class="anime-episode-status hidden"></div>
          <div id="anime-episode-player-area" class="anime-episode-player-area hidden"></div>
          <div id="anime-episodes-list" class="anime-episodes-list"></div>
          <div id="anime-episodes-pager" class="anime-episodes-pager hidden">
            <button id="anime-episodes-prev" class="btn btn-secondary btn-sm" type="button" onclick="loadAnimeEpisodes(animeEpisodePage - 1)">Anterior</button>
            <span id="anime-episodes-page-label" class="card-meta"></span>
            <button id="anime-episodes-next" class="btn btn-secondary btn-sm" type="button" onclick="loadAnimeEpisodes(animeEpisodePage + 1)">Próxima</button>
          </div>
        </section>
      </div>
    </section>

    <section id="tab-downloads" class="hidden">
      <div class="section-header">
        <h2>Fila de Downloads</h2>
        <button class="btn btn-secondary btn-sm" onclick="refreshTasks()">Atualizar</button>
      </div>
      <div id="tasks-list"></div>
    </section>

    <section id="tab-library" class="hidden">
      <div id="shelf-gate" class="empty-state shelf-gate">
        <p id="shelf-gate-message">A Estante com favoritos e coleções está disponível para usuários validados.</p>
        <button id="shelf-gate-button" class="btn btn-sm" type="button" onclick="openAccessModal()">Validar token</button>
      </div>
      <div id="shelf-content" class="hidden">
        <div class="section-header">
          <div>
            <h2>Minha Estante</h2>
            <div class="card-meta">Favoritos e coleções salvos neste navegador</div>
          </div>
          <div class="toolbar-group">
            <button class="btn btn-secondary btn-sm" type="button" onclick="openCreateCollectionModal()">Nova coleção</button>
            <button class="btn btn-sm" type="button" onclick="openAnimeFavoriteModal()">Adicionar anime</button>
          </div>
        </div>
        <div class="backup-tools">
          <div class="backup-tools-copy">
            <strong>Backup dos seus dados</strong>
            <div class="card-meta">Estante, últimos lidos e progresso de leitura ficam apenas neste navegador.</div>
          </div>
          <div class="toolbar-group">
            <button class="btn btn-secondary btn-sm backup-export-button" type="button" onclick="exportLocalBackup()">
              <svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M21 15v4a2 2 0 0 1-2 2H5a2 2 0 0 1-2-2v-4"/><path d="m7 10 5 5 5-5"/><path d="M12 15V3"/></svg>
              Exportar JSON
            </button>
            <label class="btn btn-sm backup-import-label" for="backup-import-file">
              <svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M21 15v4a2 2 0 0 1-2 2H5a2 2 0 0 1-2-2v-4"/><path d="m17 8-5-5-5 5"/><path d="M12 3v12"/></svg>
              Importar JSON
              <input id="backup-import-file" type="file" accept=".json,application/json" style="display:none;" onchange="importLocalBackup(event)" />
            </label>
          </div>
        </div>
        <div class="section-header">
          <h2>Coleções</h2>
        </div>
        <div id="shelf-collections-grid" class="shelf-collections-grid"></div>
        <div class="section-header">
          <h2 id="shelf-items-title">Obras salvas</h2>
        </div>
        <div class="shelf-filters" aria-label="Filtrar Estante">
          <button class="btn btn-secondary btn-sm shelf-filter active" data-shelf-filter="all" onclick="setShelfFilter('all')">Tudo</button>
          <button class="btn btn-secondary btn-sm shelf-filter" data-shelf-filter="favorites" onclick="setShelfFilter('favorites')">Favoritos</button>
          <button class="btn btn-secondary btn-sm shelf-filter" data-shelf-filter="manga-favorites" onclick="setShelfFilter('manga-favorites')">Mangás favoritos</button>
          <button class="btn btn-secondary btn-sm shelf-filter" data-shelf-filter="anime-favorites" onclick="setShelfFilter('anime-favorites')">Animes favoritos</button>
        </div>
        <div id="shelf-items-grid" class="grid shelf-items-grid"></div>
      </div>

      <div id="library-history-block" class="hidden">
        <div class="section-header">
          <div>
            <h2>Últimos vistos</h2>
            <div class="card-meta">Mangás e animes visualizados recentemente</div>
          </div>
        </div>
        <div id="library-history-grid"></div>
      </div>

      <div id="library-reading-block" class="hidden">
        <div class="section-header">
          <h2>Continue de onde parou</h2>
        </div>
        <div id="library-reading-grid"></div>
      </div>

      <div class="section-header">
        <h2>Biblioteca Completa de Downloads</h2>
        <div style="display:flex;gap:8px;flex-wrap:wrap;">
          <button class="btn btn-secondary btn-sm prepare-offline-btn" onclick="prepareOfflineLibrary()">Preparar para offline</button>
          <button class="btn btn-secondary btn-sm" onclick="loadLibrary()">Atualizar</button>
        </div>
      </div>
      <div id="library-grid" class="grid"></div>
    </section>

    <footer class="site-footer" aria-label="Rodapé">
      <div class="site-footer-brand">
        <span class="site-footer-name">Syndra</span>
        <span class="site-footer-caption">um produto de</span>
        <a href="https://www.instagram.com/Syradevops/" target="_blank" rel="noopener noreferrer">@Syradevops</a>
      </div>
      <div class="site-footer-contact">
        <p class="site-footer-help">Suporte ou dúvidas?</p>
        <a href="mailto:Syradevops@gmail.com">Syradevops@gmail.com</a>
      </div>
    </footer>
  </main>

  <!-- MODAL PARA VER CAPÍTULOS DE UM MANGÁ BAIXADO -->
  <div id="library-modal" class="modal-backdrop hidden" onclick="closeLibraryModal(event)">
    <div class="modal-box" onclick="event.stopPropagation()" style="max-width: 900px;">
      <div class="modal-head">
        <strong id="lib-modal-title" style="font-size: 1.15rem;">Mangá Baixado</strong>
        <button class="btn btn-sm btn-secondary" onclick="closeLibraryModal()">Fechar</button>
      </div>

      <div class="modal-body" style="background: #ffffff; text-align: left; max-height: 75vh; overflow-y: auto;">
        <div id="lib-modal-items" class="slides-track"></div>
      </div>
    </div>
  </div>

  <div id="shelf-collection-create-modal" class="modal-backdrop hidden" onclick="closeShelfModal(event, 'shelf-collection-create-modal')">
    <section class="access-dialog" role="dialog" aria-modal="true" aria-labelledby="shelf-collection-create-title" onclick="event.stopPropagation()">
      <div class="access-heading">
        <h2 id="shelf-collection-create-title">Nova coleção</h2>
        <button class="access-close" type="button" onclick="closeShelfModal(null, 'shelf-collection-create-modal')" aria-label="Fechar">&times;</button>
      </div>
      <form class="token-form" onsubmit="createShelfCollection(event)">
        <label for="shelf-collection-name">Nome da coleção</label>
        <input id="shelf-collection-name" class="search-input" type="text" maxlength="60" placeholder="Ex.: Para ler depois" required />
        <button class="btn" type="submit">Criar coleção</button>
      </form>
    </section>
  </div>

  <div id="anime-favorite-modal" class="modal-backdrop hidden" onclick="closeShelfModal(event, 'anime-favorite-modal')">
    <section class="access-dialog" role="dialog" aria-modal="true" aria-labelledby="anime-favorite-title" onclick="event.stopPropagation()">
      <div class="access-heading">
        <h2 id="anime-favorite-title">Adicionar anime favorito</h2>
        <button class="access-close" type="button" onclick="closeShelfModal(null, 'anime-favorite-modal')" aria-label="Fechar">&times;</button>
      </div>
      <form class="token-form" onsubmit="saveManualAnime(event)">
        <label for="anime-favorite-name">Nome do anime</label>
        <input id="anime-favorite-name" class="search-input" type="text" maxlength="160" required />
        <label for="anime-favorite-url">Link do anime</label>
        <input id="anime-favorite-url" class="search-input" type="url" placeholder="https://" required />
        <label for="anime-favorite-cover">Link da capa (opcional)</label>
        <input id="anime-favorite-cover" class="search-input" type="url" placeholder="https://" />
        <button class="btn" type="submit">Salvar nos favoritos</button>
      </form>
    </section>
  </div>

  <div id="shelf-collection-picker-modal" class="modal-backdrop hidden" onclick="closeShelfModal(event, 'shelf-collection-picker-modal')">
    <section class="access-dialog" role="dialog" aria-modal="true" aria-labelledby="shelf-collection-picker-title" onclick="event.stopPropagation()">
      <div class="access-heading">
        <h2 id="shelf-collection-picker-title">Adicionar à coleção</h2>
        <button class="access-close" type="button" onclick="closeShelfModal(null, 'shelf-collection-picker-modal')" aria-label="Fechar">&times;</button>
      </div>
      <p id="shelf-collection-picker-help" class="card-meta"></p>
      <form id="shelf-collection-picker-form" class="token-form" onsubmit="addShelfItemToSelectedCollection(event)">
        <label for="shelf-collection-picker-select">Escolha uma coleção</label>
        <select id="shelf-collection-picker-select" class="select-input"></select>
        <button id="shelf-collection-picker-submit" class="btn" type="submit">Adicionar</button>
      </form>
      <button class="btn btn-secondary btn-sm" type="button" style="margin-top:12px;" onclick="openCreateCollectionFromPicker()">Criar coleção</button>
    </section>
  </div>

  <div id="image-modal" class="modal-backdrop hidden" onclick="closeModal(event)">
    <div class="modal-box" onclick="event.stopPropagation()">
      <div class="modal-head">
        <strong id="modal-title">Visualização</strong>
        <div style="display: flex; gap: 8px;">
          <a id="modal-download-btn" class="btn btn-sm btn-success hidden" href="#" download>Baixar Imagem</a>
          <button class="btn btn-sm btn-secondary" onclick="closeModal()">Fechar</button>
        </div>
      </div>
      <div class="modal-body"><img id="modal-img" src="" alt="Preview" /></div>
    </div>
  </div>

  <div id="toast" class="toast hidden"></div>

  <div id="support-modal" class="modal-backdrop hidden" role="dialog" aria-modal="true" aria-labelledby="support-title">
    <section class="support-dialog">
      <div class="support-heading">
        <div class="support-symbol" aria-hidden="true">
          <svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.7" stroke-linecap="round" stroke-linejoin="round"><circle cx="12" cy="12" r="9"/><path d="M15.5 8.5c-.7-.8-1.8-1.2-3.1-1.2-1.8 0-3 .9-3 2.2 0 3.4 6.2 1.4 6.2 4.7 0 1.4-1.3 2.5-3.4 2.5-1.4 0-2.7-.5-3.6-1.5M12 5.2v13.6"/></svg>
        </div>
        <div>
          <div class="support-eyebrow">Feito para a comunidade</div>
          <h2 id="support-title" class="support-title">Ajude o Syndra a continuar</h2>
        </div>
      </div>
      <p class="support-intro">O Syndra é um app feito para a comunidade e precisa de apoio para crescer. Se quiser contribuir, você pode fazer uma doação via Pix ou assinar o plano mensal Pró por <strong>R$ 2,90</strong> para ter acesso aos benefícios da comunidade abaixo.</p>
      <div class="plan-table-wrap">
        <table class="plan-table">
          <thead><tr><th>Benefício</th><th>Free</th><th>Pró <span class="plan-price">R$ 2,90/mês</span></th></tr></thead>
          <tbody>
            <tr><td>Leituras web</td><td>Até 3 por dia</td><td>Ilimitadas</td></tr>
            <tr><td>Downloads de capítulos por vez</td><td>Até 5 por lote</td><td>Até 15 por lote</td></tr>
            <tr><td>Favoritos e coleções</td><td>Não salva favoritos</td><td>Favoritos e coleções separadas</td></tr>
            <tr><td>Acesso aos lançamentos</td><td>7 dias de atraso</td><td>Prioritário</td></tr>
            <tr><td>Notificações</td><td>Ocasionalmente</td><td>—</td></tr>
          </tbody>
        </table>
      </div>
      <div class="support-payment">
        <div class="pix-qr"><img src="/api/pix-qr.svg" data-api-resource="/api/pix-qr.svg" alt="QR code com a chave Pix Syradevops@gmail.com" /></div>
        <div class="pix-copy">
          <strong>Contribua via Pix</strong><br />
          <a class="pix-email" href="mailto:Syradevops@gmail.com">Syradevops@gmail.com</a><br />
          Envie o Pix e o comprovante para nosso e-mail. Retornaremos com seu código.
        </div>
      </div>
      <label class="support-ack"><input id="support-ack" type="checkbox" onchange="supportAckChanged()" /> Li esta mensagem</label>
      <div class="support-actions">
        <button id="support-close" class="btn btn-secondary btn-sm" type="button" onclick="closeSupportModal()" disabled>Fechar</button>
        <button id="support-token" class="btn btn-sm" type="button" onclick="openTokenFromSupport()" disabled>Já recebi meu código</button>
      </div>
    </section>
  </div>

  <div id="read-limit-modal" class="modal-backdrop hidden" role="dialog" aria-modal="true" aria-labelledby="read-limit-title">
    <section class="support-dialog limit-dialog">
      <div class="support-heading">
        <div class="support-symbol" aria-hidden="true">
          <svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.7" stroke-linecap="round" stroke-linejoin="round"><rect x="4" y="10" width="16" height="11" rx="2"/><path d="M8 10V7a4 4 0 0 1 8 0v3"/><circle cx="12" cy="15.5" r="1"/><path d="M12 16.5v1.5"/></svg>
        </div>
        <div>
          <div class="support-eyebrow">Leituras web</div>
          <h2 id="read-limit-title" class="support-title">Limite diário atingido</h2>
        </div>
      </div>
      <p class="support-intro">Você já usou suas 3 leituras web gratuitas de hoje. Você ainda pode baixar quantos capítulos quiser em PDF e ler seus downloads; ou assinar o plano Pró por <strong>R$ 2,90/mês</strong> para ter leituras web ilimitadas. Sua cota gratuita volta amanhã.</p>
      <div class="support-payment">
        <div class="pix-qr"><img src="/api/pix-qr.svg" data-api-resource="/api/pix-qr.svg" alt="QR code com a chave Pix Syradevops@gmail.com" /></div>
        <div class="pix-copy">
          <strong>Como apoiar via Pix</strong>
          <ol class="limit-steps">
            <li>Faça o Pix para a chave <strong>Syradevops@gmail.com</strong>.</li>
            <li>Envie o comprovante para <a href="mailto:Syradevops@gmail.com">nosso e-mail</a>.</li>
            <li>Retornaremos com seu código de acesso.</li>
          </ol>
        </div>
      </div>
      <div class="support-actions">
        <button class="btn btn-secondary btn-sm" type="button" onclick="closeReadLimitModal()">Fechar</button>
        <button class="btn btn-sm" type="button" onclick="openAccessFromReadLimit()">Inserir chave</button>
      </div>
    </section>
  </div>

  <div id="download-limit-modal" class="modal-backdrop hidden" role="dialog" aria-modal="true" aria-labelledby="download-limit-title" onclick="closeDownloadLimitModal(event)">
    <section class="support-dialog limit-dialog" onclick="event.stopPropagation()">
      <div class="support-heading">
        <div class="support-symbol" aria-hidden="true">
          <svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.7" stroke-linecap="round" stroke-linejoin="round"><path d="M5 8 8.5 11 12 5l3.5 6L19 8l-1.5 10h-11L5 8Z"/><path d="M7 21h10"/></svg>
        </div>
        <div>
          <div class="support-eyebrow">Downloads de mangá</div>
          <h2 id="download-limit-title" class="support-title">Limite por lote atingido</h2>
        </div>
      </div>
      <p id="download-limit-message" class="support-intro"></p>
      <div class="support-actions">
        <button class="btn btn-secondary btn-sm" type="button" onclick="closeDownloadLimitModal()">Entendi</button>
        <button id="download-limit-upgrade" class="btn btn-sm" type="button" onclick="openAccessFromDownloadLimit()">Conhecer o Pró</button>
      </div>
    </section>
  </div>

  <div id="access-modal" class="modal-backdrop hidden" role="dialog" aria-modal="true" aria-labelledby="access-title" onclick="closeAccessModal(event)">
    <section class="access-dialog" onclick="event.stopPropagation()">
      <div class="access-heading">
        <h2 id="access-title">Código de acesso</h2>
        <button class="access-close" type="button" onclick="closeAccessModal()" aria-label="Fechar">&times;</button>
      </div>
      <div id="access-guide" class="access-guide">
        <p>Para receber seu token, contribua via Pix ou assine o plano Pró por <strong>R$ 2,90/mês</strong>. Envie o comprovante para nosso e-mail e retornaremos com seu código.</p>
        <div class="support-payment">
          <div class="pix-qr"><img src="/api/pix-qr.svg" data-api-resource="/api/pix-qr.svg" alt="QR code com a chave Pix Syradevops@gmail.com" /></div>
          <div class="pix-copy">
            <strong>Chave Pix (e-mail)</strong><br />
            <a class="pix-email" href="mailto:Syradevops@gmail.com">Syradevops@gmail.com</a>
            <ol class="limit-steps">
              <li>Escaneie o QR ou copie a chave Pix.</li>
              <li>Envie o comprovante por e-mail.</li>
              <li>Aguarde seu token de acesso.</li>
            </ol>
          </div>
        </div>
      </div>
      <form id="token-form" class="token-form" onsubmit="validateAccessToken(event)">
        <label for="access-token">Digite o código que recebeu</label>
        <input id="access-token" class="search-input" type="text" autocomplete="off" placeholder="Seu token" required />
        <button id="token-submit" class="btn" type="submit">Validar token</button>
        <p id="token-feedback" class="token-feedback" role="status"></p>
      </form>
      <div id="access-success" class="access-success hidden" role="status">
        <svg class="access-success-icon" viewBox="0 0 48 48" fill="none" stroke="currentColor" stroke-width="3" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><circle cx="24" cy="24" r="19"/><path d="m14 24 7 7 14-15"/></svg>
        <span><span id="access-success-title">Token validado</span><br /><span id="access-success-message">Usuário validado</span></span>
      </div>
    </section>
  </div>

  <div id="api-settings-modal" class="modal-backdrop hidden" role="dialog" aria-modal="true" aria-labelledby="api-settings-title" onclick="closeApiSettings(event)">
    <section class="access-dialog api-settings-dialog" onclick="event.stopPropagation()">
      <div class="access-heading">
        <h2 id="api-settings-title">Endereço da API</h2>
        <button class="access-close" type="button" onclick="closeApiSettings()" aria-label="Fechar">&times;</button>
      </div>
      <svg class="api-settings-art" viewBox="0 0 96 96" fill="none" stroke="currentColor" stroke-width="3" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">
        <circle cx="48" cy="48" r="13"/>
        <path d="M41 8h14l2 9a32 32 0 0 1 7 3l8-5 10 10-5 8a32 32 0 0 1 3 7l9 2v14l-9 2a32 32 0 0 1-3 7l5 8-10 10-8-5a32 32 0 0 1-7 3l-2 9H41l-2-9a32 32 0 0 1-7-3l-8 5-10-10 5-8a32 32 0 0 1-3-7l-9-2V41l9-2a32 32 0 0 1 3-7l-5-8 10-10 8 5a32 32 0 0 1 7-3l2-8Z"/>
        <circle cx="75" cy="21" r="4" fill="currentColor" stroke="none"/>
      </svg>
      <p class="api-settings-copy">O Syndra é um projeto novo e estamos trabalhando muito para que ele fique cada vez melhor. Por custos financeiros ou problemas técnicos, o endereço da API pode mudar. Se receber um endereço novo pelos nossos meios de contato ou redes sociais oficiais, cole-o aqui. O app passará a usar essa rota para atualizar sua Biblioteca e buscar lançamentos e atualizações. Use somente um endereço oficial: a API precisa oferecer rotas compatíveis com o Syndra e permitir acesso pelo navegador (CORS).</p>
      <form class="api-settings-form" onsubmit="saveApiSettings(event)">
        <label for="api-base-input">Endereço base da API</label>
        <input id="api-base-input" class="search-input" type="url" inputmode="url" autocomplete="url" placeholder="https://api.exemplo.com" />
        <p class="api-settings-help">Cole o endereço raiz do servidor. O Syndra acrescenta automaticamente as rotas necessárias. Deixe vazio para usar o endereço atual.</p>
        <div class="api-connection-status" role="status" aria-live="polite">
          <span id="api-modal-status-dot" class="api-status-dot" aria-hidden="true"></span>
          <span id="api-connection-text">Verificando conexão...</span>
        </div>
        <p id="api-settings-feedback" class="api-settings-feedback" role="status"></p>
        <div class="api-settings-actions">
          <button class="btn btn-secondary btn-sm" type="button" onclick="closeApiSettings()">Cancelar</button>
          <button id="api-settings-save" class="btn btn-sm" type="submit">Salvar e sincronizar</button>
        </div>
      </form>
    </section>
  </div>

  <div id="confirm-modal" class="modal-backdrop hidden" role="dialog" aria-modal="true" aria-labelledby="confirm-title" aria-describedby="confirm-message" onclick="resolveConfirmModal(false)">
    <section class="access-dialog" onclick="event.stopPropagation()">
      <div class="access-heading">
        <h2 id="confirm-title">Confirmar ação</h2>
        <button class="access-close" type="button" onclick="resolveConfirmModal(false)" aria-label="Fechar">&times;</button>
      </div>
      <p id="confirm-message" class="access-guide"></p>
      <div class="support-actions">
        <button class="btn btn-secondary btn-sm" type="button" onclick="resolveConfirmModal(false)">Cancelar</button>
        <button id="confirm-accept" class="btn btn-sm btn-danger" type="button" onclick="resolveConfirmModal(true)">Confirmar</button>
      </div>
    </section>
  </div>

  <script>
    let currentManga = null;
    let currentMangaIsOffline = false;
    let chapterPreviewGeneration = 0;
    let animeCatalogRequestId = 0;
    let animeCatalogPage = 1;
    let animeCatalogPageOffset = 0;
    let animeCatalogCyclePages = 0;
    let animeCatalogHasMore = false;
    let animeCatalogLoaded = false;
    let animeCatalogLoading = false;
    let animeCatalogObserver = null;
    let animeCatalogEventsInitialized = false;
    let animeGenresLoaded = false;
    let animeGenresLoading = false;
    let animeCatalogItems = [];
    let currentCatalogAnime = null;
    let animeEpisodePage = 1;
    let animeEpisodeHasNextPage = false;
    let animeEpisodeRequestId = 0;
    let currentAnimeEpisode = null;
    let currentAnimeEpisodeUrl = "";
    let animeAdaptationRequestId = 0;
    let animePlayerRequestId = 0;
    let animePlayerInstance = null;
    let animePlayerCandidates = [];
    let animePlayerIndex = 0;
    let animePlayerIsOpening = false;
    let youtubeIframeApiPromise = null;
    let chapterReader = { name: "", url: "", pages: [], index: 0, requestId: 0, offlinePath: null, webReadCounted: false, webReadReservation: null, prefetchedPages: new Set() };
    let readerTouchStart = null;
    let readerMode = "single";
    let readerProgressObserver = null;
    let readerProgressScrollTarget = null;
    let readerProgressScrollHandler = null;
    let readerProgressFrame = 0;
    let readerProgressGeneration = 0;
    let webtoonPageRatios = new Map();
    let chaptersAsc = true;
    let detailsOrigin = "search";
    let filteredChapters = [];
    let chapterViewMode = "slides";
    let chapterPage = 1;
    let globalLibraryData = [];
    let currentOfflineWork = null;
    let chapterPreviewObserver = null;
    let homeLibraryRequest = null;
    let appConfirmResolver = null;
    let offlineDbPromise = null;
    const OFFLINE_DB_NAME = "syndra-pwa-offline";
    const OFFLINE_API_CACHE_NAME = "syndra-pwa-api-v1";
    const OFFLINE_FILE_CACHE_NAME = "syndra-pwa-files-v1";
    const OFFLINE_IMAGE_CACHE_NAME = "syndra-pwa-images-v1";
    const API_BASE_STORAGE_KEY = "syndra_api_base_url";
    const DEVICE_ID_STORAGE_KEY = "syndra_device_id";
    function createSyndraDeviceId() {
      try {
        const stored = localStorage.getItem(DEVICE_ID_STORAGE_KEY) || "";
        if (/^[a-f0-9]{32}$/.test(stored)) return stored;
      } catch (_) {}
      const bytes = new Uint8Array(16);
      try {
        crypto.getRandomValues(bytes);
      } catch (_) {
        for (let index = 0; index < bytes.length; index++) bytes[index] = Math.floor(Math.random() * 256);
      }
      const deviceId = Array.from(bytes, byte => byte.toString(16).padStart(2, "0")).join("");
      try { localStorage.setItem(DEVICE_ID_STORAGE_KEY, deviceId); } catch (_) {}
      return deviceId;
    }
    const SYNDRA_DEVICE_ID = createSyndraDeviceId();
    let apiBaseOverride = "";
    let apiBaseLoadError = "";
    let apiHealthRequest = null;
    let apiHealthController = null;
    let apiHealthRequestId = 0;
    let apiRetryTimer = null;
    let apiRetryDelay = 5000;
    function normalizeApiBase(value) {
      const raw = String(value || "").trim();
      if (!raw) return "";
      let parsed;
      try {
        parsed = new URL(raw);
      } catch (_) {
        throw new Error("Informe um endereço completo, começando com http:// ou https://.");
      }
      if (!["http:", "https:"].includes(parsed.protocol)) throw new Error("O endereço da API precisa usar HTTP ou HTTPS.");
      if (parsed.username || parsed.password) throw new Error("Não inclua usuário ou senha no endereço da API.");
      if (parsed.search || parsed.hash) throw new Error("O endereço base não pode conter parâmetros ou fragmento.");
      if (window.location.protocol === "https:" && parsed.protocol !== "https:") {
        throw new Error("Este site exige um endereço HTTPS para a API.");
      }
      let pathname = parsed.pathname.replace(/\/+$/, "");
      pathname = pathname.replace(/\/api$/i, "");
      return `${parsed.origin}${pathname}`;
    }
    try {
      const savedApiBase = localStorage.getItem(API_BASE_STORAGE_KEY) || "";
      apiBaseOverride = normalizeApiBase(savedApiBase);
    } catch (error) {
      apiBaseLoadError = error.message || "O endereço salvo da API é inválido.";
      console.error("O endereço salvo da API do Syndra não pôde ser carregado.", error);
    }
    function apiUrl(path) {
      const route = String(path || "");
      const normalizedRoute = route.startsWith("/") ? route : `/${route}`;
      const base = apiBaseOverride && navigator.onLine ? apiBaseOverride : window.location.origin;
      const url = new URL(normalizedRoute, `${base}/`);
      if (url.pathname.startsWith("/api/")) url.searchParams.set("device_id", SYNDRA_DEVICE_ID);
      return url.href;
    }
    function localApiUrl(path) {
      const url = new URL(String(path || ""), window.location.origin);
      if (url.pathname.startsWith("/api/")) url.searchParams.set("device_id", SYNDRA_DEVICE_ID);
      return url.href;
    }
    const nativeFetch = window.fetch.bind(window);
    window.fetch = (input, init) => {
      let requestUrl;
      try {
        const rawUrl = input instanceof Request ? input.url : input instanceof URL ? input.href : String(input);
        requestUrl = new URL(rawUrl, window.location.href);
      } catch (_) {
        return nativeFetch(input, init);
      }
      if (requestUrl.origin !== window.location.origin || !requestUrl.pathname.startsWith("/api/")) {
        return nativeFetch(input, init);
      }
      const targetUrl = apiUrl(`${requestUrl.pathname}${requestUrl.search}${requestUrl.hash}`);
      const targetRequest = input instanceof Request
        ? nativeFetch(new Request(targetUrl, input), init)
        : nativeFetch(targetUrl, init);
      const method = String(init?.method || (input instanceof Request ? input.method : "GET")).toUpperCase();
      if (!apiBaseOverride || method !== "GET" || new URL(targetUrl).origin === window.location.origin) return targetRequest;
      return targetRequest.catch(error => {
        if (error.name === "AbortError") throw error;
        return nativeFetch(input, init);
      });
    };
    const refreshedDownloadTasks = new Set();
    const downloadCacheRetryAt = new Map();
    let taskFetchFailed = false;
    const chapterPageSize = 30;
    const textSearch = { query: "", results: [] };
    const genreSearch = { slug: "", label: "", page: 0, loading: false, done: false, seen: new Set(), items: [], requestId: 0 };
    const ICONS = {
      dl: '<svg class="icon-svg" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2"><path d="M21 15v4a2 2 0 0 1-2 2H5a2 2 0 0 1-2-2v-4"/><polyline points="7 10 12 15 17 10"/><line x1="12" y1="15" x2="12" y2="3"/></svg>',
      img: '<svg class="icon-svg" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2"><rect x="3" y="3" width="18" height="18" rx="2"/><circle cx="9" cy="9" r="2"/><path d="m21 15-3.086-3.086a2 2 0 0 0-2.828 0L6 21"/></svg>',
      globe: '<svg class="icon-svg" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2"><circle cx="12" cy="12" r="10"/><path d="M12 2a14.5 14.5 0 0 0 0 20 14.5 14.5 0 0 0 0-20"/><path d="M2 12h20"/></svg>',
      sort: '<svg class="icon-svg" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2"><path d="m3 16 4 4 4-4"/><path d="M7 20V4"/><path d="m21 8-4-4-4 4"/><path d="M17 4v16"/></svg>',
      film: '<svg class="icon-svg" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2"><rect x="2" y="4" width="20" height="16" rx="2"/><path d="m10 9 5 3-5 3V9z"/></svg>',
      list: '<svg class="icon-svg" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2"><line x1="8" y1="6" x2="21" y2="6"/><line x1="8" y1="12" x2="21" y2="12"/><line x1="8" y1="18" x2="21" y2="18"/><line x1="3" y1="6" x2="3.01" y2="6"/><line x1="3" y1="12" x2="3.01" y2="12"/><line x1="3" y1="18" x2="3.01" y2="18"/></svg>',
      star: '<svg class="icon-svg" viewBox="0 0 24 24" fill="currentColor"><polygon points="12 2 15.09 8.26 22 9.27 17 14.14 18.18 21.02 12 17.77 5.82 21.02 7 14.14 2 9.27 8.91 8.26 12 2"/></svg>',
      folder: '<svg class="icon-svg" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2"><path d="M20 20a2 2 0 0 0 2-2V8a2 2 0 0 0-2-2h-7.9a2 2 0 0 1-1.69-.9L9.6 3.9A2 2 0 0 0 7.93 3H4a2 2 0 0 0-2 2v13a2 2 0 0 0 2 2Z"/></svg>',
      copy: '<svg class="icon-svg" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><rect x="8" y="8" width="13" height="13" rx="2"/><path d="M16 8V5a2 2 0 0 0-2-2H5a2 2 0 0 0-2 2v9a2 2 0 0 0 2 2h3"/></svg>'
    };
    function ico(n) { return ICONS[n] || ""; }

    const THEME_ICONS = {
      light: '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><circle cx="12" cy="12" r="4"/><path d="M12 2v2m0 16v2M4.93 4.93l1.42 1.42m11.3 11.3 1.42 1.42M2 12h2m16 0h2M4.93 19.07l1.42-1.42m11.3-11.3 1.42-1.42"/></svg>',
      dark: '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M20.2 15.1A8.5 8.5 0 0 1 8.9 3.8 8.5 8.5 0 1 0 20.2 15.1Z"/></svg>'
    };

    function applyTheme(theme, persist = false) {
      const selectedTheme = theme === "dark" ? "dark" : "light";
      document.documentElement.dataset.theme = selectedTheme;
      const button = document.getElementById("theme-toggle");
      if (button) {
        const isDark = selectedTheme === "dark";
        button.innerHTML = isDark ? THEME_ICONS.dark : THEME_ICONS.light;
        button.title = isDark ? "Tema escuro ativo; alternar para tema claro" : "Tema claro ativo; alternar para tema escuro";
        button.setAttribute("aria-label", button.title);
      }
      if (persist) {
        try {
          localStorage.setItem("syndra_theme", selectedTheme);
        } catch (err) {
          showToast("Não foi possível salvar a preferência de tema.");
        }
      }
    }

    function toggleTheme() {
      applyTheme(document.documentElement.dataset.theme === "dark" ? "light" : "dark", true);
    }

    function initTheme() {
      applyTheme(document.documentElement.dataset.theme, false);
    }

    let accessValidated = false;
    let accessCredential = "";
    let accessSessionRejected = false;
    const SHELF_STORAGE_KEY = "syndra_shelf_data";
    const BACKUP_FORMAT = "syndra-browser-backup";
    const BACKUP_VERSION = 1;
    let shelfData = { items: [], collections: [] };
    const FAVORITES_COLLECTION_ID = "__favorites__";
    let shelfFilter = "all";
    let activeShelfCollectionId = "";
    let pendingShelfItemId = null;
    const DAILY_WEB_READ_LIMIT = 3;
    let pendingWebReadSlots = 0;

    function localDateKey() {
      const now = new Date();
      return `${now.getFullYear()}-${String(now.getMonth() + 1).padStart(2, "0")}-${String(now.getDate()).padStart(2, "0")}`;
    }

    function getDailyWebReadUsage() {
      const today = localDateKey();
      let raw;
      try {
        raw = localStorage.getItem("syndra_web_read_usage");
      } catch (_) {
        showToast("Não foi possível verificar o limite diário neste navegador.");
        return null;
      }
      if (!raw) return { date: today, count: 0 };
      let saved;
      try {
        saved = JSON.parse(raw);
      } catch (_) {
        return { date: today, count: 0 };
      }
      if (!saved || saved.date !== today || !Number.isInteger(saved.count) || saved.count < 0) {
        return { date: today, count: 0 };
      }
      return { date: today, count: saved.count };
    }

    function reserveDailyWebRead() {
      if (isAccessValidated()) return { allowed: true, counted: false, date: localDateKey() };
      const usage = getDailyWebReadUsage();
      if (!usage) return { allowed: false, reason: "storage" };
      if (usage.count + pendingWebReadSlots >= DAILY_WEB_READ_LIMIT) return { allowed: false, reason: "limit" };
      pendingWebReadSlots++;
      return { allowed: true, counted: true, date: usage.date };
    }

    function releaseDailyWebRead(reservation) {
      if (!reservation || !reservation.counted) return;
      pendingWebReadSlots = Math.max(0, pendingWebReadSlots - 1);
      reservation.counted = false;
    }

    function commitDailyWebRead(reservation) {
      if (!reservation || !reservation.counted) return true;
      releaseDailyWebRead(reservation);
      if (isAccessValidated()) return true;
      const usage = getDailyWebReadUsage();
      if (!usage) return "storage";
      if (usage.count >= DAILY_WEB_READ_LIMIT) return "limit";
      usage.count++;
      try {
        localStorage.setItem("syndra_web_read_usage", JSON.stringify(usage));
      } catch (_) {
        showToast("Não foi possível registrar esta leitura. Tente novamente.");
        return "storage";
      }
      return true;
    }

    function openReadLimitModal() {
      document.getElementById("read-limit-modal").classList.remove("hidden");
    }

    function openDownloadLimitModal(selectedCount) {
      const isPro = isAccessValidated();
      const message = isPro
        ? `Você selecionou ${selectedCount} capítulos. O limite do plano Pró é de até 15 por lote. Divida a seleção em lotes menores para continuar.`
        : `Você selecionou ${selectedCount} capítulos. No plano Free, o limite é de 5 por lote. Com o plano Pró, por R$ 2,90/mês e uma chave validada, você pode baixar até 15 capítulos por lote.${selectedCount > 15 ? " Mesmo no Pró, será necessário dividir esta seleção em mais de um lote." : ""}`;
      document.getElementById("download-limit-message").textContent = message;
      document.getElementById("download-limit-upgrade").classList.toggle("hidden", isPro);
      document.getElementById("download-limit-modal").classList.remove("hidden");
    }

    function closeDownloadLimitModal(event) {
      if (event && event.target !== event.currentTarget) return;
      document.getElementById("download-limit-modal").classList.add("hidden");
    }

    function openAccessFromDownloadLimit() {
      closeDownloadLimitModal();
      openAccessModal();
    }

    function closeReadLimitModal() {
      document.getElementById("read-limit-modal").classList.add("hidden");
    }

    function openAccessFromReadLimit() {
      closeReadLimitModal();
      openAccessModal();
    }

    function isAccessValidated() {
      if (accessSessionRejected) return false;
      if (accessValidated) return true;
      try {
        accessCredential = localStorage.getItem("syndra_access_token") || "";
        accessValidated = localStorage.getItem("syndra_access_validated") === "1";
      } catch (_) {}
      return accessValidated;
    }

    function getShelfCredential() {
      if (accessCredential) return accessCredential;
      try {
        accessCredential = localStorage.getItem("syndra_access_token") || "";
      } catch (_) {}
      return accessCredential;
    }

    function updateAccessStatus() {
      const button = document.getElementById("access-status");
      const icon = document.getElementById("access-status-icon");
      const validated = isAccessValidated();
      button.classList.toggle("validated", validated);
      document.getElementById("access-logout").classList.toggle("hidden", !validated);
      button.title = validated ? "Usuário validado" : "Inserir token";
      button.setAttribute("aria-label", button.title);
      icon.innerHTML = validated
        ? '<circle cx="8" cy="16" r="4"/><path d="m11 13 9-9m-4 0 4 4"/>'
        : '<circle cx="12" cy="12" r="9"/><path d="m5.6 18.4 12.8-12.8"/>';
    }

    function setApiStatus(state, message) {
      const online = state === "online";
      document.getElementById("api-nav-status-dot").classList.toggle("online", online);
      document.getElementById("api-modal-status-dot").classList.toggle("online", online);
      document.getElementById("api-connection-text").textContent = message;
      const status = document.getElementById("connection-status");
      const statusLabel = state === "online"
        ? "Online"
        : state === "checking"
          ? "Reconectando..."
          : navigator.onLine ? "API indisponível" : "Modo Offline";
      status.classList.remove("online", "checking", "offline");
      status.classList.add(state === "online" ? "online" : state === "checking" ? "checking" : "offline");
      document.getElementById("connection-status-label").textContent = statusLabel;
      status.title = `${message} Clique para verificar novamente.`;
      status.setAttribute("aria-label", statusLabel + ". " + message + " Clique para verificar novamente.");
      const button = document.getElementById("api-settings-button");
      button.title = online ? "API online e funcionando" : `API offline ou desatualizada: ${message}`;
      button.setAttribute("aria-label", button.title);
    }

    function scheduleApiReconnect() {
      if (!navigator.onLine || apiRetryTimer) return;
      apiRetryTimer = setTimeout(() => {
        apiRetryTimer = null;
        checkApiConnection();
      }, apiRetryDelay);
      apiRetryDelay = Math.min(apiRetryDelay * 2, 60000);
    }

    function updateApiResourceUrls() {
      document.querySelectorAll("[data-api-resource]").forEach(resource => {
        const path = resource.dataset.apiResource;
        if (path) resource.src = apiUrl(path);
      });
    }

    async function checkApiConnection() {
      if (apiHealthRequest) return apiHealthRequest;
      if (apiRetryTimer) {
        clearTimeout(apiRetryTimer);
        apiRetryTimer = null;
      }
      if (!navigator.onLine) {
        setApiStatus("offline", "Offline — sem conexão com a internet.");
        return false;
      }

      setApiStatus("checking", "Verificando conexão com a API...");
      const requestId = ++apiHealthRequestId;
      const request = (async () => {
        const controller = new AbortController();
        apiHealthController = controller;
        const timeout = setTimeout(() => controller.abort(), 8000);
        try {
          const response = await window.fetch(apiUrl("/api/health"), {
            method: "GET",
            cache: "no-store",
            signal: controller.signal
          });
          if (!response.ok) throw new Error(`resposta HTTP ${response.status}`);
          const data = await response.json();
          if (!data || data.ok !== true || data.service !== "syndra") {
            throw new Error("resposta incompatível com o Syndra");
          }
          if (requestId === apiHealthRequestId) {
            apiRetryDelay = 5000;
            setApiStatus("online", "Online e funcionando.");
          }
          return true;
        } catch (error) {
          const reason = error.name === "AbortError" ? "tempo limite excedido" : error.message || "falha de conexão";
          if (requestId === apiHealthRequestId) {
            setApiStatus("offline", `Offline ou desatualizada — ${reason}.`);
            scheduleApiReconnect();
          }
          return false;
        } finally {
          clearTimeout(timeout);
        }
      })();
      apiHealthRequest = request;
      try {
        return await request;
      } finally {
        if (requestId === apiHealthRequestId) {
          apiHealthRequest = null;
          apiHealthController = null;
        }
      }
    }

    function openApiSettings() {
      document.getElementById("api-base-input").value = apiBaseOverride;
      document.getElementById("api-settings-feedback").textContent = apiBaseLoadError;
      document.getElementById("api-settings-feedback").classList.remove("online");
      document.getElementById("api-settings-modal").classList.remove("hidden");
      if (apiBaseLoadError) setApiStatus("offline", apiBaseLoadError);
      else checkApiConnection();
    }

    function closeApiSettings(event) {
      if (event && event.target !== event.currentTarget) return;
      document.getElementById("api-settings-modal").classList.add("hidden");
    }

    async function saveApiSettings(event) {
      event.preventDefault();
      const feedback = document.getElementById("api-settings-feedback");
      const saveButton = document.getElementById("api-settings-save");
      feedback.textContent = "";
      feedback.classList.remove("online");
      saveButton.disabled = true;
      saveButton.textContent = "Salvando...";
      try {
        const nextBase = normalizeApiBase(document.getElementById("api-base-input").value);
        try {
          if (nextBase) localStorage.setItem(API_BASE_STORAGE_KEY, nextBase);
          else localStorage.removeItem(API_BASE_STORAGE_KEY);
        } catch (_) {
          throw new Error("Não foi possível salvar o endereço neste navegador.");
        }
        apiBaseOverride = nextBase;
        apiBaseLoadError = "";
        apiHealthRequestId++;
        if (apiHealthController) apiHealthController.abort();
        apiHealthController = null;
        apiHealthRequest = null;
        updateApiResourceUrls();
        const connected = await checkApiConnection();
        const refreshResults = await Promise.allSettled([
          refreshOfflineLibraryViews(),
          refreshTasks()
        ]);
        reloadDiscover();
        const refreshFailed = refreshResults.some(result => result.status === "rejected");
        if (!connected) {
          feedback.textContent = "Endereço salvo. A API está indisponível; os dados locais permanecem no dispositivo.";
        } else if (refreshFailed) {
          feedback.textContent = "API conectada, mas algumas seções não puderam ser atualizadas. Tente novamente.";
        } else {
          feedback.textContent = "API conectada. Biblioteca, fila e destaques foram atualizados.";
          feedback.classList.add("online");
        }
        reloadSearchLaunches();
        if (currentManga && !isChapterReaderOpen()) {
          await openManga(currentManga.url, currentManga.fonte, detailsOrigin, currentOfflineWork);
        }
      } catch (error) {
        feedback.textContent = error.message || "Não foi possível salvar o endereço da API.";
      } finally {
        saveButton.disabled = false;
        saveButton.textContent = "Salvar e sincronizar";
      }
    }

    async function logoutAccess() {
      if (!isAccessValidated()) return;
      if (!await confirmAction("Deseja sair do acesso validado?", { title: "Sair do Syndra", confirmLabel: "Sair", danger: true })) return;
      try {
        localStorage.removeItem("syndra_access_validated");
        localStorage.removeItem("syndra_access_token");
      } catch (_) {
        showToast("Não foi possível encerrar o acesso neste navegador.");
        return;
      }
      accessValidated = false;
      accessCredential = "";
      accessSessionRejected = false;
      closeAccessModal();
      updateAccessStatus();
      loadShelf();
      updateMangaShelfButtons();
      showToast("Você saiu do acesso validado.");
    }

    function openAccessModal(forceToken = false) {
      const validated = isAccessValidated();
      const tokenRequired = !validated || forceToken;
      document.getElementById("access-guide").classList.toggle("hidden", validated);
      document.getElementById("token-form").classList.toggle("hidden", !tokenRequired);
      document.getElementById("access-success").classList.toggle("hidden", tokenRequired);
      document.getElementById("access-success-title").textContent = validated ? "Token validado" : "";
      document.getElementById("access-success-message").textContent = validated ? "Usuário validado" : "";
      document.getElementById("access-modal").classList.remove("hidden");
      if (tokenRequired) {
        document.getElementById("token-feedback").textContent = "";
        document.getElementById("access-token").value = "";
        document.getElementById("access-token").focus();
      }
    }

    function closeAccessModal(event) {
      if (event && event.target !== event.currentTarget) return;
      document.getElementById("access-modal").classList.add("hidden");
    }

    async function validateAccessToken(event) {
      event.preventDefault();
      const button = document.getElementById("token-submit");
      const feedback = document.getElementById("token-feedback");
      button.disabled = true;
      button.textContent = "Validando...";
      feedback.textContent = "";
      try {
        const token = document.getElementById("access-token").value.trim();
        const response = await fetch("/api/validate-token", {
          method: "POST",
          headers: { "Content-Type": "application/json" },
          body: JSON.stringify({ token })
        });
        const data = await response.json();
        if (!response.ok) throw new Error(data.detail || "Não foi possível validar o token.");
        if (!data.valid) {
          feedback.textContent = "Token inválido. Confira o código e tente novamente.";
          return;
        }
        accessValidated = true;
        accessCredential = token;
        accessSessionRejected = false;
        try {
          localStorage.setItem("syndra_access_validated", "1");
          localStorage.setItem("syndra_access_token", token);
        } catch (_) {
          showToast("Token validado, mas não será lembrado após fechar o navegador.");
        }
        updateAccessStatus();
        loadShelf();
        updateMangaShelfButtons();
        document.getElementById("access-guide").classList.add("hidden");
        document.getElementById("token-form").classList.add("hidden");
        document.getElementById("access-success-title").textContent = "Token validado";
        document.getElementById("access-success-message").textContent = "Usuário validado";
        document.getElementById("access-success").classList.remove("hidden");
      } catch (err) {
        feedback.textContent = err.message;
      } finally {
        button.disabled = false;
        button.textContent = "Validar token";
      }
    }

    function supportAckChanged() {
      const enabled = document.getElementById("support-ack").checked;
      document.getElementById("support-close").disabled = !enabled;
      document.getElementById("support-token").disabled = !enabled;
    }

    function closeSupportModal() {
      document.getElementById("support-modal").classList.add("hidden");
    }

    function openTokenFromSupport() {
      closeSupportModal();
      openAccessModal();
    }

    function initSupportPrompt() {
      if (isAccessValidated()) {
        updateAccessStatus();
        return;
      }
      updateAccessStatus();
      let alreadyShown = false;
      try {
        alreadyShown = sessionStorage.getItem("syndra_support_notice_seen") === "1";
        if (!alreadyShown) sessionStorage.setItem("syndra_support_notice_seen", "1");
      } catch (_) {}
      if (!alreadyShown) document.getElementById("support-modal").classList.remove("hidden");
    }

    function esc(str) {
      return String(str ?? "").replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;").replace(/"/g, "&quot;").replace(/'/g, "&#39;");
    }

    const ERROR_VISUALS = {
      offline: {
        kicker: "SEM CONEXÃO",
        title: "Você está offline",
        message: "Conecte-se à internet ou abra um capítulo que já foi salvo neste dispositivo.",
        art: `<svg viewBox="0 0 180 150" fill="none" xmlns="http://www.w3.org/2000/svg" aria-hidden="true"><circle cx="87" cy="73" r="63" fill="#EEF1FF"/><path d="M37 67c28-25 72-25 100 0M51 83c20-17 52-17 72 0M67 98c11-9 29-9 40 0" stroke="#7180E8" stroke-width="8" stroke-linecap="round"/><path d="m43 128 94-106" stroke="#E27886" stroke-width="10" stroke-linecap="round"/><circle cx="143" cy="118" r="17" fill="#FFF" stroke="#D8DFFC" stroke-width="3"/><path d="m136 118 5 5 9-11" stroke="#7180E8" stroke-width="3" stroke-linecap="round" stroke-linejoin="round"/></svg>`
      },
      network: {
        kicker: "FALHA NA CONEXÃO",
        title: "Não conseguimos falar com o serviço",
        message: "A conexão foi interrompida ou o servidor não respondeu. Verifique a rede e tente novamente.",
        art: `<svg viewBox="0 0 180 150" fill="none" xmlns="http://www.w3.org/2000/svg" aria-hidden="true"><circle cx="87" cy="73" r="63" fill="#EEF1FF"/><path d="M45 95h79a20 20 0 0 0 1-40 31 31 0 0 0-58-5 23 23 0 0 0-22 45Z" fill="#FFF" stroke="#7482E5" stroke-width="4"/><path d="m70 73 12 12m0-12L70 85m26-12 12 12m0-12L96 85" stroke="#E27886" stroke-width="5" stroke-linecap="round"/><path d="M79 111h17" stroke="#7482E5" stroke-width="5" stroke-linecap="round"/></svg>`
      },
      server: {
        kicker: "SERVIÇO INDISPONÍVEL",
        title: "O servidor encontrou um problema",
        message: "A solicitação chegou ao servidor, mas não pôde ser concluída agora. Tente novamente em instantes.",
        art: `<svg viewBox="0 0 180 150" fill="none" xmlns="http://www.w3.org/2000/svg" aria-hidden="true"><circle cx="87" cy="73" r="63" fill="#FFF4E8"/><rect x="39" y="39" width="82" height="31" rx="9" fill="#FFF" stroke="#E5A85F" stroke-width="4"/><rect x="39" y="79" width="82" height="31" rx="9" fill="#FFF" stroke="#E5A85F" stroke-width="4"/><circle cx="54" cy="54" r="4" fill="#E5A85F"/><circle cx="54" cy="94" r="4" fill="#E5A85F"/><path d="M69 54h38M69 94h22" stroke="#E8D0B1" stroke-width="5" stroke-linecap="round"/><circle cx="128" cy="106" r="20" fill="#FFF" stroke="#E27886" stroke-width="4"/><path d="M128 95v12m0 7v1" stroke="#E27886" stroke-width="4" stroke-linecap="round"/></svg>`
      },
      missing: {
        kicker: "CONTEÚDO NÃO ENCONTRADO",
        title: "Não encontramos este conteúdo",
        message: "O endereço pode estar incorreto ou o conteúdo pode ter sido removido.",
        art: `<svg viewBox="0 0 180 150" fill="none" xmlns="http://www.w3.org/2000/svg" aria-hidden="true"><circle cx="87" cy="73" r="63" fill="#EEF1FF"/><path d="M37 49c17-7 34-4 50 7v56c-16-11-33-14-50-7V49Z" fill="#7482E5"/><path d="M137 49c-17-7-34-4-50 7v56c16-11 33-14 50-7V49Z" fill="#FFF" stroke="#C9D1F2" stroke-width="3"/><path d="M56 67c8-2 15-1 22 3m-22 10c8-2 15-1 22 3" stroke="#DDE2FF" stroke-width="4" stroke-linecap="round"/><circle cx="128" cy="39" r="20" fill="#FFF" stroke="#E5A85F" stroke-width="4"/><path d="M128 30v10m0 6v1" stroke="#E5A85F" stroke-width="4" stroke-linecap="round"/></svg>`
      },
      generic: {
        kicker: "ALGO NÃO SAIU COMO ESPERADO",
        title: "Não foi possível concluir esta ação",
        message: "Ocorreu um problema inesperado. Tente novamente; se continuar, os detalhes técnicos podem ajudar no diagnóstico.",
        art: `<svg viewBox="0 0 180 150" fill="none" xmlns="http://www.w3.org/2000/svg" aria-hidden="true"><circle cx="87" cy="73" r="63" fill="#EEF1FF"/><path d="M88 37 99 57l23-3-7 22 16 17-22 7-8 22-18-14-22 8 1-23-18-14 20-11 4-23 20 9 20-10Z" fill="#FFF" stroke="#7482E5" stroke-width="4" stroke-linejoin="round"/><path d="M82 67h12m-12 13h12m-12 13h7" stroke="#9AA5E9" stroke-width="4" stroke-linecap="round"/><path d="m40 34 3 6 7 1-5 5 1 7-6-3-6 3 1-7-5-5 7-1 3-6Z" fill="#E5A85F"/></svg>`
      }
    };

    function classifyError(error) {
      const text = String(error?.message || error || "");
      if (!navigator.onLine) return "offline";
      if (/failed to fetch|networkerror|load failed|err_internet/i.test(text)) return "network";
      if (/\b404\b|not found|não encontrad|inexistente/i.test(text)) return "missing";
      if (/\b(?:429|5\d\d)\b|servidor|temporariamente|timeout/i.test(text)) return "server";
      return "generic";
    }

    function renderErrorPanel(container, error, options = {}) {
      const target = typeof container === "string" ? document.getElementById(container) : container;
      if (!target) return;
      const kind = options.kind || classifyError(error);
      const visual = ERROR_VISUALS[kind] || ERROR_VISUALS.generic;
      const technical = String(error?.message || "");
      const actions = options.retry
        ? `<button class="btn btn-sm" type="button" data-error-retry>${esc(options.retryLabel || "Tentar novamente")}</button>`
        : "";
      const dismiss = options.dismissible
        ? `<button class="error-panel-dismiss" type="button" data-error-dismiss aria-label="Fechar mensagem">×</button>`
        : "";
      target.innerHTML = `<section class="error-panel${options.compact ? " error-panel-compact" : ""}" role="alert">
        <div class="error-panel-art">${visual.art}</div>
        <div class="error-panel-content">
          <div class="error-panel-kicker">${visual.kicker}</div>
          <h3>${esc(options.title || visual.title)}</h3>
          <p>${esc(options.message || visual.message)}</p>
          ${technical ? `<details class="error-panel-details"><summary>Ver detalhes técnicos</summary><code>${esc(technical)}</code></details>` : ""}
          ${actions ? `<div class="error-panel-actions">${actions}</div>` : ""}
        </div>
        ${dismiss}
      </section>`;
      const retryButton = target.querySelector("[data-error-retry]");
      if (retryButton && typeof options.retry === "function") retryButton.addEventListener("click", options.retry);
      const dismissButton = target.querySelector("[data-error-dismiss]");
      if (dismissButton) dismissButton.addEventListener("click", () => {
        target.classList.add("hidden");
        target.innerHTML = "";
      });
    }

    function showToast(msg) {
      const el = document.getElementById("toast");
      el.textContent = msg;
      el.classList.remove("hidden");
      clearTimeout(window.__toastTimer);
      window.__toastTimer = setTimeout(() => el.classList.add("hidden"), 3500);
    }

    function confirmAction(message, options = {}) {
      if (appConfirmResolver) resolveConfirmModal(false);
      return new Promise(resolve => {
        appConfirmResolver = resolve;
        document.getElementById("confirm-title").textContent = options.title || "Confirmar ação";
        document.getElementById("confirm-message").textContent = message;
        const accept = document.getElementById("confirm-accept");
        accept.textContent = options.confirmLabel || "Confirmar";
        accept.className = `btn btn-sm${options.danger ? " btn-danger" : ""}`;
        document.getElementById("confirm-modal").classList.remove("hidden");
        accept.focus();
      });
    }

    function resolveConfirmModal(accepted) {
      document.getElementById("confirm-modal").classList.add("hidden");
      const resolve = appConfirmResolver;
      appConfirmResolver = null;
      if (resolve) resolve(accepted);
    }

    function proxyUrl(imgUrl, referer = "", download = false, filename = "imagem") {
      if (!imgUrl) return "";
      const params = new URLSearchParams({ url: imgUrl, referer: referer || "", download: download ? "1" : "0", filename: filename });
      return apiUrl(`/api/proxy-image?${params.toString()}`);
    }

    function timeAgo(ts) {
      if (!ts) return "";
      const s = Math.max(0, Math.floor((Date.now() - ts) / 1000));
      if (s < 60) return "agora há pouco";
      const m = Math.floor(s / 60);
      if (m < 60) return `há ${m} min`;
      const h = Math.floor(m / 60);
      if (h < 24) return `há ${h} h`;
      const d = Math.floor(h / 24);
      if (d < 30) return `há ${d} dia${d > 1 ? "s" : ""}`;
      return new Date(ts).toLocaleDateString("pt-BR");
    }

    function getHistory() {
      try {
        const mangaHistory = JSON.parse(localStorage.getItem("manga_recent_history") || "[]");
        const animeHistory = JSON.parse(localStorage.getItem("anime_recent_history") || "[]");
        const combined = [
          ...(Array.isArray(mangaHistory) ? mangaHistory.map(item => ({ ...item, kind: "manga" })) : []),
          ...(Array.isArray(animeHistory) ? animeHistory.map(item => ({ ...item, kind: "anime" })) : [])
        ];
        return combined
          .filter(item => item && typeof item === "object")
          .sort((a, b) => (Number(b.ts) || 0) - (Number(a.ts) || 0))
          .slice(0, 24);
      } catch (_) { return []; }
    }

    function removeHistoryItem(key) {
      try {
        const mangaHistory = JSON.parse(localStorage.getItem("manga_recent_history") || "[]");
        if (Array.isArray(mangaHistory)) {
          localStorage.setItem("manga_recent_history", JSON.stringify(mangaHistory.filter(i => i.url !== key)));
        }
        const animeHistory = JSON.parse(localStorage.getItem("anime_recent_history") || "[]");
        if (Array.isArray(animeHistory)) {
          localStorage.setItem("anime_recent_history", JSON.stringify(animeHistory.filter(i => String(i.id) !== key)));
        }
      } catch (_) {}
      loadHomeHistory();
    }

    async function clearHistory() {
      if (!await confirmAction("Limpar todo o histórico recente?", { title: "Limpar histórico", confirmLabel: "Limpar", danger: true })) return;
      try { localStorage.removeItem("manga_recent_history"); } catch (_) {}
      try { localStorage.removeItem("anime_recent_history"); } catch (_) {}
      loadHomeHistory();
    }

    const homeHistoryAnimeById = new Map();

    function loadHomeHistory() {
      const history = getHistory();
      homeHistoryAnimeById.clear();
      const cards = history.map(item => {
        const isAnime = item.kind === "anime";
        const ref = item.fonte === "GoMangas" ? "https://gomangas.com/" : "https://mangalivre.to/";
        const downloadedWork = isAnime ? null : findDownloadedManga(item.titulo);
        const imgSrc = isAnime
          ? item.cover || item.banner || ""
          : downloadedWork?.cover
            ? localApiUrl(`/api/file?path=${encodeURIComponent(downloadedWork.cover)}`)
            : item.capa ? proxyUrl(item.capa, ref) : "";
        const when = timeAgo(item.ts);
        const removeKey = isAnime ? String(item.id) : item.url;
        const animeId = Number(item.id);
        if (isAnime && Number.isSafeInteger(animeId) && animeId > 0) {
          homeHistoryAnimeById.set(animeId, item.anime || item);
        }
        const openAction = isAnime
          ? `openRecentAnimeFromHistory(${animeId})`
          : `openManga(${JSON.stringify(item.url)}, ${JSON.stringify(item.fonte)}, "home")`;
        return `<div class="card" onclick='${openAction}'>
          <div class="card-thumb">
            ${imgSrc ? `<img src="${imgSrc}" alt="${esc(item.titulo)}" loading="lazy" onerror="this.parentElement.insertAdjacentHTML('afterbegin','<div class=card-no-img>Sem capa</div>'); this.remove();" />` : `<div class="card-no-img">Sem capa</div>`}
            ${item.nota ? `<span class="rating-tag">${ico("star")} ${esc(item.nota)}</span>` : ""}
          </div>
          <div class="card-body">
            <div class="card-title">${esc(item.titulo)}</div>
            ${isAnime ? `<div class="card-meta">Anime · ${esc(item.episodes ? `${item.episodes} episódios` : "Último visto")}</div>` : (item.ultimo_capitulo ? `<div class="card-meta">Último: ${esc(item.ultimo_capitulo)}</div>` : "")}
            <div style="display:flex;justify-content:space-between;align-items:center;gap:8px;margin-top:auto;padding-top:6px;">
              <span class="card-meta">${when ? "Visto " + esc(when) : ""}</span>
              <button class="btn btn-sm btn-danger" style="padding:3px 8px;" title="Remover do histórico" onclick='event.stopPropagation(); removeHistoryItem(${JSON.stringify(removeKey)})'>✕</button>
            </div>
          </div>
        </div>`;
      }).join("");
      [
        { blockId: "home-history-block", gridId: "home-history-grid" },
        { blockId: "library-history-block", gridId: "library-history-grid" }
      ].forEach(({ blockId, gridId }) => {
        const block = document.getElementById(blockId);
        const grid = document.getElementById(gridId);
        if (block) block.classList.toggle("hidden", !history.length);
        if (grid) grid.innerHTML = cards;
      });
    }

    function openRecentAnimeFromHistory(animeId) {
      const anime = homeHistoryAnimeById.get(Number(animeId));
      if (anime) openAnimeInApp(anime);
    }

    function getRecentChapterHistory() {
      try {
        const history = JSON.parse(localStorage.getItem("manga_recent_chapters") || "[]");
        if (!Array.isArray(history)) return [];
        const latestByManga = new Set();
        const uniqueHistory = history
          .filter(item => item && typeof item === "object")
          .sort((a, b) => (Number(b.ts) || 0) - (Number(a.ts) || 0))
          .filter(item => {
            const key = recentChapterMangaKey(item);
            if (!key || latestByManga.has(key)) return false;
            latestByManga.add(key);
            return true;
          });
        if (uniqueHistory.length !== history.length) {
          localStorage.setItem("manga_recent_chapters", JSON.stringify(uniqueHistory));
        }
        return uniqueHistory;
      } catch (_) { return []; }
    }

    function recentChapterMangaKey(item) {
      const url = String(item?.mangaUrl || "").split(/[?#]/, 1)[0].replace(/\/+$/, "").toLowerCase();
      return url || `${String(item?.fonte || "").toLowerCase()}:${normalizeMangaTitle(item?.titulo)}`;
    }

    function removeRecentChapterHistory(mangaKey) {
      try {
        const remaining = getRecentChapterHistory()
          .filter(item => recentChapterMangaKey(item) !== mangaKey);
        localStorage.setItem("manga_recent_chapters", JSON.stringify(remaining));
      } catch (_) {
        showToast("Não foi possível remover este item do Continue lendo.");
        return;
      }
      loadRecentChapterHistory();
      showToast("Item removido do Continue lendo.");
    }

    const recentAnimeEpisodeById = new Map();

    function loadRecentChapterHistory() {
      const mangaHistory = getRecentChapterHistory().map(item => ({ ...item, kind: "manga" }));
      const animeHistory = getRecentAnimeEpisodeHistory().map(item => ({ ...item, kind: "anime" }));
      const history = [...mangaHistory, ...animeHistory]
        .sort((a, b) => (Number(b.ts) || 0) - (Number(a.ts) || 0))
        .slice(0, 30);
      recentAnimeEpisodeById.clear();
      const cards = history.map(item => {
        if (item.kind === "anime") {
          const anime = item.anime || item;
          const cover = item.cover || anime.cover || anime.banner || "";
          const audioLabel = item.audio === "dub" ? "Dublado" : "Legendado";
          const animeId = Number(item.id);
          if (Number.isSafeInteger(animeId) && animeId > 0) {
            recentAnimeEpisodeById.set(animeId, anime);
          }
          const audio = item.audio === "dub" ? "dub" : "sub";
          return `<div class="card">
            <div class="card-thumb">
              ${cover ? `<img src="${esc(cover)}" alt="${esc(item.titulo || anime.title)}" loading="lazy" onerror="this.outerHTML='<div class=card-no-img>Sem capa</div>'" />` : `<div class="card-no-img">Sem capa</div>`}
              <span class="pill tag-anime" style="position:absolute;left:8px;top:8px;">Anime</span>
            </div>
            <div class="card-body">
              <div class="card-title">${esc(item.titulo || anime.title)}</div>
              <div class="card-meta">Episódio ${Number(item.episodeNumber)} · ${esc(audioLabel)}</div>
              <div style="display:flex;gap:8px;align-items:center;margin-top:auto;padding-top:6px;">
                <button class="btn btn-sm" onclick='resumeRecentAnimeEpisodeFromHistory(${animeId}, ${Number(item.episodeNumber)}, ${JSON.stringify(audio)})'>Continuar assistindo</button>
                <button class="btn btn-sm btn-danger" type="button" title="Remover do Continue assistindo" aria-label="Remover do Continue assistindo" onclick="event.stopPropagation();removeRecentAnimeEpisodeHistory(${animeId})">×</button>
              </div>
            </div>
          </div>`;
        }
        const ref = item.fonte === "GoMangas" ? "https://gomangas.com/" : item.mangaUrl;
        const downloadedWork = findDownloadedManga(item.titulo);
        const cover = downloadedWork?.cover
          ? localApiUrl(`/api/file?path=${encodeURIComponent(downloadedWork.cover)}`)
          : item.capa ? proxyUrl(item.capa, ref) : "";
        const pageIndex = Number.isFinite(Number(item.pageIndex)) ? Number(item.pageIndex) : 0;
        return `<div class="card">
          <div class="card-thumb">
            ${cover ? `<img src="${cover}" alt="${esc(item.titulo)}" loading="lazy" onerror="this.outerHTML='<div class=card-no-img>Sem capa</div>'" />` : `<div class="card-no-img">Sem capa</div>`}
          </div>
          <div class="card-body">
            <div class="card-title">${esc(item.titulo)}</div>
            <div class="card-meta">${esc(item.chapterName)}</div>
            <div class="card-meta">Página ${pageIndex + 1}${item.totalPages ? ` de ${item.totalPages}` : ""}</div>
            <div style="display:flex;gap:8px;align-items:center;margin-top:auto;padding-top:6px;">
              <button class="btn btn-sm" onclick='resumeRecentChapter(${JSON.stringify(item.mangaUrl)}, ${JSON.stringify(item.fonte)}, ${JSON.stringify(item.chapterName)}, ${JSON.stringify(item.chapterUrl)}, ${pageIndex})'>Continuar lendo</button>
              <button class="btn btn-sm btn-danger" type="button" data-recent-manga-key="${esc(recentChapterMangaKey(item))}" title="Remover do Continue lendo" aria-label="Remover do Continue lendo" onclick="event.stopPropagation();removeRecentChapterHistory(this.dataset.recentMangaKey)">×</button>
            </div>
          </div>
        </div>`;
      }).join("");
      [
        { blockId: "recent-chapters-block", gridId: "recent-chapters-grid" },
        { blockId: "library-reading-block", gridId: "library-reading-grid" }
      ].forEach(({ blockId, gridId }) => {
        const block = document.getElementById(blockId);
        const grid = document.getElementById(gridId);
        if (block) block.classList.toggle("hidden", !history.length);
        if (grid) grid.innerHTML = cards;
      });
    }

    function saveRecentChapterProgress() {
      if (!currentManga || !chapterReader.url || !chapterReader.pages.length) return;
      const item = {
        titulo: currentManga.titulo,
        mangaUrl: currentManga.url,
        fonte: currentManga.fonte,
        capa: currentManga.capa,
        generos: Array.isArray(currentManga.generos) ? currentManga.generos.slice(0, 20) : [],
        chapterName: chapterReader.name,
        chapterUrl: chapterReader.url,
        pageIndex: chapterReader.index,
        totalPages: chapterReader.pages.length,
        ts: Date.now()
      };
      try {
        const history = getRecentChapterHistory().filter(entry => recentChapterMangaKey(entry) !== recentChapterMangaKey(item));
        localStorage.setItem("manga_recent_chapters", JSON.stringify([item, ...history].slice(0, 30)));
      } catch (err) {
        showToast("Não foi possível salvar seu progresso de leitura.");
      }
    }

    const RECOMMENDATION_PAGES_PER_CYCLE = 3;

    function shuffleItems(items) {
      const shuffled = items.slice();
      for (let i = shuffled.length - 1; i > 0; i--) {
        const j = Math.floor(Math.random() * (i + 1));
        [shuffled[i], shuffled[j]] = [shuffled[j], shuffled[i]];
      }
      return shuffled;
    }

    function nextRecommendationOffset(currentOffset, variation = 8) {
      if (variation < 2) return 0;
      let nextOffset = Math.floor(Math.random() * variation);
      if (nextOffset === currentOffset) nextOffset = (nextOffset + 1) % variation;
      return nextOffset;
    }

    const homeLaunchFeed = { page: 0, pageOffset: 0, items: [], next: 0, seen: new Set(), loading: false, done: false, requestId: 0 };

    async function loadHomeLaunches() {
      if (homeLaunchFeed.loading || homeLaunchFeed.done) return;
      homeLaunchFeed.loading = true;
      const requestId = homeLaunchFeed.requestId;
      try {
        const page = homeLaunchFeed.pageOffset + homeLaunchFeed.page + 1;
        const response = await fetch(`/api/discover?page=${page}&order=recentes`);
        if (!response.ok) throw new Error("HTTP " + response.status);
        const data = await response.json();
        if (requestId !== homeLaunchFeed.requestId) return;
        const items = shuffleItems(Array.isArray(data.items) ? data.items : []);
        if (!items.length) {
          homeLaunchFeed.done = true;
          return;
        }
        homeLaunchFeed.page = page;
        items.forEach(item => {
          if (item.url && !homeLaunchFeed.seen.has(item.url)) {
            homeLaunchFeed.seen.add(item.url);
            homeLaunchFeed.items.push(item);
          }
        });
      } finally {
        if (requestId === homeLaunchFeed.requestId) homeLaunchFeed.loading = false;
      }
    }

    const homeAnimeFeed = { page: 0, pageOffset: 0, items: [], next: 0, seen: new Set(), loading: false, done: false, requestId: 0 };
    const homeAnimeById = {};

    async function loadHomeAnimes() {
      if (homeAnimeFeed.loading || homeAnimeFeed.done) return;
      homeAnimeFeed.loading = true;
      const requestId = homeAnimeFeed.requestId;
      try {
        const page = homeAnimeFeed.pageOffset + homeAnimeFeed.page + 1;
        const response = await fetch(`/api/anime-catalog?page=${page}`);
        if (!response.ok) throw new Error("HTTP " + response.status);
        const data = await response.json();
        if (requestId !== homeAnimeFeed.requestId) return;
        const items = shuffleItems(Array.isArray(data.items) ? data.items : []);
        homeAnimeFeed.page = page;
        items.forEach(anime => {
          if (anime && anime.id && !homeAnimeFeed.seen.has(anime.id)) {
            homeAnimeFeed.seen.add(anime.id);
            homeAnimeFeed.items.push(anime);
            homeAnimeById[anime.id] = anime;
          }
        });
        if (!items.length || !data.has_more) homeAnimeFeed.done = true;
      } finally {
        if (requestId === homeAnimeFeed.requestId) homeAnimeFeed.loading = false;
      }
    }

    async function nextHomeAnime(gen) {
      let attempts = 0;
      while (homeAnimeFeed.next >= homeAnimeFeed.items.length && !homeAnimeFeed.done && attempts++ < 3) {
        try {
          await loadHomeAnimes();
        } catch (_) {
          homeAnimeFeed.done = true; // animes são opcionais na home: falha silenciosa
          return null;
        }
        if (gen !== feed.gen) return null;
      }
      return homeAnimeFeed.next < homeAnimeFeed.items.length ? homeAnimeFeed.items[homeAnimeFeed.next++] : null;
    }

    function homeAnimeCardHtml(anime) {
      const cover = anime.cover || anime.banner || "";
      const genres = Array.isArray(anime.genres) ? anime.genres.slice(0, 2) : [];
      const tags = [
        anime.year || "",
        anime.episodes ? `${anime.episodes} episódios` : "",
        anime.score ? `★ ${(anime.score / 10).toFixed(1)}` : "",
        ...genres,
        anime.recommendationReason || ""
      ].filter(Boolean);
      const description = String(anime.description || "").replace(/<[^>]*>/g, " ").replace(/\s+/g, " ").trim();
      const id = Number(anime.id);
      return `
        <div class="dcard home-anime-card" data-anime-id="${id}" tabindex="0" role="button" aria-label="Ver detalhes de ${esc(anime.title)}" onclick="openAnimeFromHome(${id})" onkeydown="if (event.key === 'Enter' || event.key === ' ') { event.preventDefault(); openAnimeFromHome(${id}); }">
          ${cover ? `<div class="dcard-bg" style="background-image:url('${esc(cover)}')"></div>` : ""}
          ${cover ? `<img class="dcard-cover" src="${esc(cover)}" alt="${esc(anime.title)}" loading="lazy" onerror="this.style.visibility='hidden'" />` : `<div class="dcard-cover dcard-nocover">Sem capa</div>`}
          <div class="dcard-info">
            <div class="dcard-title">${esc(anime.title)}</div>
            <div class="dcard-tags"><span class="pill tag-anime">Anime</span>${tags.map(tag => `<span class="pill">${esc(tag)}</span>`).join("")}</div>
            <div class="dcard-desc">${esc(description || "Sinopse não disponível.")}</div>
            <div class="dcard-foot"><span class="btn btn-sm">Assistir →</span></div>
          </div>
        </div>`;
    }

    function openAnimeFromHome(id) {
      const anime = homeAnimeById[id];
      if (!anime) return;
      openAnimeInApp(anime);
    }

    function openAnimeInApp(anime) {
      if (!anime?.id) return;
      if (currentCatalogAnime) closeAnimeDetails();
      openAnimeTab();
      openAnimeDetails(anime);
    }

    async function nextHomeLaunch(gen) {
      while (homeLaunchFeed.next >= homeLaunchFeed.items.length && !homeLaunchFeed.done) {
        try {
          await loadHomeLaunches();
        } catch (err) {
          if (gen !== feed.gen) return null;
          showToast("Não foi possível carregar os lançamentos: " + err.message);
          return null;
        }
      }
      if (gen !== feed.gen) return null;
      return homeLaunchFeed.next < homeLaunchFeed.items.length ? homeLaunchFeed.items[homeLaunchFeed.next++] : null;
    }

    const searchLaunches = { page: 0, pageOffset: 0, loading: false, done: false, error: false, observer: null, seen: new Set(), requestId: 0 };

    function searchLaunchCardHtml(it, origin = "search") {
      const cover = it.capa ? proxyUrl(it.capa, refFor(it.fonte)) : "";
      return `<div class="dcard search-launch-card" data-url="${esc(it.url)}" onclick='openManga(${JSON.stringify(it.url)}, ${JSON.stringify(it.fonte)}, ${JSON.stringify(origin)})'>
        ${cover ? `<div class="dcard-bg" style="background-image:url('${cover}')"></div>` : ""}
        ${cover ? `<img class="dcard-cover" src="${cover}" alt="${esc(it.titulo)}" loading="lazy" onerror="this.outerHTML='<div class=&quot;dcard-cover dcard-nocover&quot;>Sem capa</div>'" />` : `<div class="dcard-cover dcard-nocover">Sem capa</div>`}
        <div class="dcard-info">
          <div class="dcard-title">${esc(it.titulo)}</div>
          <div class="dcard-tags">${tagsHtml(it)}${it.recommendationReason ? `<span class="pill">${esc(it.recommendationReason)}</span>` : ""}</div>
          <div class="dcard-desc loading">Carregando descrição...</div>
          <div class="dcard-foot"><span class="btn btn-sm">Ver obra →</span></div>
        </div>
      </div>`;
    }

    function homeLaunchCardHtml(it) {
      return `<div class="home-launch-interstitial">
        <div class="section-header">
          <div><h2>Lançamento</h2><div class="card-meta">Atualizado recentemente</div></div>
        </div>
        ${searchLaunchCardHtml(it, "home")}
      </div>`;
    }

    async function loadSearchLaunchPage() {
      if (searchLaunches.loading || searchLaunches.done) return;
      if (!navigator.onLine) {
        renderErrorPanel("search-launches-status", new Error("Offline"), {
          kind: "offline",
          title: "Lançamentos indisponíveis offline",
          message: "Conecte-se para carregar novos lançamentos. Sua Biblioteca continua disponível.",
          compact: true,
          retryLabel: "Tentar novamente",
          retry: () => loadSearchLaunchPage()
        });
        return;
      }
      if (searchLaunches.page >= RECOMMENDATION_PAGES_PER_CYCLE) {
        reloadSearchLaunches(true);
        return;
      }
      searchLaunches.loading = true;
      searchLaunches.error = false;
      const requestId = searchLaunches.requestId;
      const status = document.getElementById("search-launches-status");
      status.textContent = "Carregando lançamentos...";
      try {
        const nextPage = searchLaunches.pageOffset + searchLaunches.page + 1;
        const response = await fetch(`/api/discover?page=${nextPage}&order=recentes`);
        if (!response.ok) throw new Error("HTTP " + response.status);
        const data = await response.json();
        if (requestId !== searchLaunches.requestId) return;
        const items = shuffleItems(Array.isArray(data.items) ? data.items : []);
        const novos = items.filter(it => it.url && !searchLaunches.seen.has(it.url));
        if (!items.length) {
          if (searchLaunches.page > 0) {
            reloadSearchLaunches(true);
            return;
          }
          searchLaunches.done = true;
          status.textContent = searchLaunches.page ? "Você chegou ao fim dos lançamentos." : "Nenhum lançamento encontrado no momento.";
          return;
        }
        searchLaunches.page = nextPage;
        const list = document.getElementById("search-launches-list");
        novos.forEach(it => {
          searchLaunches.seen.add(it.url);
          feedItems[it.url] = it;
        });
        list.insertAdjacentHTML("beforeend", novos.map(searchLaunchCardHtml).join(""));
        list.querySelectorAll(".search-launch-card:not([data-obs])").forEach(card => {
          card.dataset.obs = "1";
          briefObserver.observe(card);
        });
        status.textContent = "";
      } catch (err) {
        if (requestId !== searchLaunches.requestId) return;
        searchLaunches.error = true;
        renderErrorPanel(status, err, {
          title: "Não foi possível carregar os lançamentos",
          message: "Verifique sua conexão e tente atualizar a lista.",
          compact: true,
          retryLabel: "Tentar novamente",
          retry: () => loadSearchLaunchPage()
        });
      } finally {
        if (requestId !== searchLaunches.requestId) return;
        searchLaunches.loading = false;
        if (searchLaunches.observer && !searchLaunches.done && !searchLaunches.error) {
          const sentinel = document.getElementById("search-launches-sentinel");
          searchLaunches.observer.unobserve(sentinel);
          searchLaunches.observer.observe(sentinel);
        }
      }
    }

    function initSearchLaunches() {
      if (searchLaunches.observer) return;
      searchLaunches.observer = new IntersectionObserver(entries => {
        if (entries.some(entry => entry.isIntersecting)) loadSearchLaunchPage();
      }, { rootMargin: "500px" });
      searchLaunches.observer.observe(document.getElementById("search-launches-sentinel"));
    }

    function reloadSearchLaunches(scrollToTop = false) {
      searchLaunches.requestId++;
      searchLaunches.seen.forEach(url => delete feedItems[url]);
      searchLaunches.pageOffset = nextRecommendationOffset(searchLaunches.pageOffset);
      searchLaunches.page = 0;
      searchLaunches.loading = false;
      searchLaunches.done = false;
      searchLaunches.error = false;
      searchLaunches.seen = new Set();
      const list = document.getElementById("search-launches-list");
      list.querySelectorAll(".search-launch-card[data-obs]").forEach(card => briefObserver.unobserve(card));
      list.innerHTML = "";
      document.getElementById("search-launches-status").textContent = "";
      if (searchLaunches.observer) {
        const sentinel = document.getElementById("search-launches-sentinel");
        searchLaunches.observer.unobserve(sentinel);
        searchLaunches.observer.observe(sentinel);
      }
      if (scrollToTop) document.getElementById("search-launches-list").scrollIntoView({ behavior: "smooth", block: "start" });
      if (!document.getElementById("tab-search").classList.contains("hidden")) loadSearchLaunchPage();
    }

    function showSearchLanding() {
      if (document.getElementById("genre-select")?.value) return;
      if (document.getElementById("search-input").value.trim()) return;
      if (!document.getElementById("details-wrapper").classList.contains("hidden")) return;
      document.getElementById("search-landing").classList.remove("hidden");
      document.getElementById("results-wrapper").classList.add("hidden");
      document.getElementById("search-empty").classList.add("hidden");
      loadMangaRecommendations(true);
    }

    function searchInputChanged() {
      const query = document.getElementById("search-input").value.trim();
      loadMangaRecommendations();
      const hasQuery = Boolean(query);
      if (hasQuery) {
        document.getElementById("search-landing").classList.add("hidden");
        if (query !== textSearch.query) {
          document.getElementById("results-wrapper").classList.add("hidden");
          document.getElementById("search-empty").classList.add("hidden");
        }
      } else {
        showSearchLanding();
      }
    }

    function switchTab(tabId, restoreSearch = true) {
      if (tabId !== "tab-search") disconnectChapterPreviewObserver();
      if (tabId !== "tab-search" && isChapterReaderOpen()) stopReaderProgressTracking();
      document.querySelectorAll("main > section").forEach(s => s.classList.add("hidden"));
      document.getElementById(tabId).classList.remove("hidden");
      document.querySelectorAll(".tab-btn").forEach(b => {
        b.classList.toggle("active", b.dataset.tab === tabId);
      });
      if (tabId === "tab-search") {
        if (restoreSearch) restoreSearchResults();
        initSearchLaunches();
        if (currentManga && readerMode === "webtoon" && isChapterReaderOpen() &&
            !document.getElementById("details-wrapper").classList.contains("hidden")) {
          observeWebtoonProgress();
        }
      }
    }

    function openAnimeTab() {
      switchTab("tab-anime");
      initAnimeCatalogCardEvents();
      initAnimeCatalogScroll();
      loadAnimeGenres();
      loadAnimeRecommendations(true);
      if (!animeCatalogLoaded) loadAnimeCatalog(false);
    }

    function initAnimeCatalogCardEvents() {
      if (animeCatalogEventsInitialized) return;
      const grid = document.getElementById("anime-catalog-grid");
      const openCard = event => {
        const card = event.target.closest(".anime-catalog-card[data-anime-id]");
        if (!card || !grid.contains(card)) return;
        if (event.type === "keydown") {
          if (event.key !== "Enter" && event.key !== " ") return;
          event.preventDefault();
        }
        const anime = animeCatalogItems.find(item => String(item.id) === card.dataset.animeId);
        if (anime) openAnimeDetails(anime);
      };
      grid.addEventListener("click", openCard);
      grid.addEventListener("keydown", openCard);
      animeCatalogEventsInitialized = true;
    }

    function initAnimeCatalogScroll() {
      if (animeCatalogObserver || !("IntersectionObserver" in window)) return;
      const sentinel = document.getElementById("anime-catalog-sentinel");
      animeCatalogObserver = new IntersectionObserver(entries => {
        if (entries.some(entry => entry.isIntersecting)) loadMoreAnimeCatalog();
      }, { rootMargin: "600px" });
      animeCatalogObserver.observe(sentinel);
    }

    function updateAnimeCatalogScroll() {
      const sentinel = document.getElementById("anime-catalog-sentinel");
      const fallbackButton = document.getElementById("anime-catalog-more-wrap");
      const recommendationMode = !document.getElementById("anime-search-input").value.trim()
        && !document.getElementById("anime-genre-select").value;
      const canRefreshRecommendations = recommendationMode && animeCatalogCyclePages > 1;
      const canLoadMore = animeCatalogHasMore || canRefreshRecommendations;
      if (animeCatalogObserver) {
        animeCatalogObserver.unobserve(sentinel);
        if (canLoadMore) animeCatalogObserver.observe(sentinel);
        fallbackButton.classList.add("hidden");
      } else {
        fallbackButton.classList.toggle("hidden", !canLoadMore);
      }
    }

    async function loadAnimeGenres() {
      if (animeGenresLoaded || animeGenresLoading) return;
      animeGenresLoading = true;
      const status = document.getElementById("anime-genres-status");
      const select = document.getElementById("anime-genre-select");
      status.textContent = "Carregando gêneros...";
      try {
        const response = await fetch("/api/anime-genres");
        const data = await response.json();
        if (!response.ok) throw new Error(data.detail || "Não foi possível carregar os gêneros.");
        const genres = Array.isArray(data.genres)
          ? data.genres.filter(genre => typeof genre === "string" && genre.trim())
          : [];
        if (!genres.length) throw new Error("A API não retornou gêneros disponíveis.");
        select.innerHTML = `<option value="">Todos os gêneros</option>${genres.map(genre => `<option value="${esc(genre)}">${esc(genre)}</option>`).join("")}`;
        animeGenresLoaded = true;
        status.textContent = "";
      } catch (error) {
        status.textContent = `Não foi possível carregar os gêneros: ${error.message}`;
      } finally {
        animeGenresLoading = false;
      }
    }

    function changeAnimeGenre() {
      animeCatalogLoaded = false;
      animeCatalogPageOffset = 0;
      animeCatalogCyclePages = 0;
      loadAnimeCatalog(false);
    }

    function animeSearchInputChanged() {
      const query = document.getElementById("anime-search-input").value.trim();
      loadAnimeRecommendations();
      animeCatalogRequestId++;
      animeCatalogLoading = false;
      animeCatalogItems = [];
      animeCatalogHasMore = false;
      document.getElementById("anime-catalog-grid").innerHTML = "";
      if (!query) {
        animeCatalogLoaded = false;
        loadAnimeCatalog(false);
        return;
      }
      document.getElementById("anime-catalog-status").textContent = "Pressione Pesquisar para ver apenas títulos que correspondam ao termo.";
      updateAnimeCatalogScroll();
    }

    function animeStatusLabel(status) {
      return ({
        FINISHED: "Concluído",
        RELEASING: "Em exibição",
        NOT_YET_RELEASED: "Em breve",
        CANCELLED: "Cancelado",
        HIATUS: "Em pausa"
      })[status] || "Status não informado";
    }

    function renderAnimeCatalogCard(anime) {
      const cover = anime.cover || "";
      const banner = anime.banner || cover;
      const tags = [
        "Anime",
        animeStatusLabel(anime.status),
        anime.year || "",
        anime.episodes ? `${anime.episodes} episódios` : "Episódios em atualização",
        anime.score ? `★ ${(anime.score / 10).toFixed(1)}` : "",
        ...(Array.isArray(anime.genres) ? anime.genres.slice(0, 3) : [])
      ].filter(Boolean);
      const description = String(anime.description || "").replace(/\s+/g, " ").trim();
      return `<article class="dcard search-launch-card anime-catalog-card" data-anime-id="${Number(anime.id)}" tabindex="0" role="button" aria-label="Ver detalhes de ${esc(anime.title)}">
        ${banner ? `<div class="anime-catalog-backdrop"><img src="${esc(banner)}" alt="" loading="lazy" /></div>` : ""}
        ${cover ? `<img class="dcard-cover" src="${esc(cover)}" alt="Capa de ${esc(anime.title)}" loading="lazy" />` : `<div class="dcard-cover dcard-nocover">Sem capa</div>`}
        <div class="dcard-info">
          <div class="dcard-title">${esc(anime.title)}</div>
          <div class="dcard-tags">${tags.map(tag => `<span class="pill">${esc(tag)}</span>`).join("")}</div>
          <div class="dcard-desc">${esc(description || "Sinopse não disponível.")}</div>
          <div class="dcard-foot"><span class="btn btn-sm">Ver detalhes →</span></div>
        </div>
      </article>`;
    }

    async function loadAnimeCatalog(append) {
      if (append && (animeCatalogLoading || !animeCatalogHasMore)) return;
      const requestId = ++animeCatalogRequestId;
      animeCatalogLoading = true;
      const query = document.getElementById("anime-search-input").value.trim();
      const genre = document.getElementById("anime-genre-select").value;
      const recommendationMode = !query && !genre;
      loadAnimeRecommendations();
      const page = append ? animeCatalogPage + 1 : recommendationMode ? animeCatalogPageOffset + 1 : 1;
      const status = document.getElementById("anime-catalog-status");
      const grid = document.getElementById("anime-catalog-grid");
      document.getElementById("anime-catalog-more-wrap").classList.add("hidden");
      if (!append) {
        animeCatalogItems = [];
        animeCatalogHasMore = false;
        grid.innerHTML = "";
      }
      status.textContent = append ? "Carregando mais animes..." : "Carregando catálogo...";
      try {
        const params = new URLSearchParams({ q: query, page: String(page) });
        if (genre) params.set("genre", genre);
        const response = await fetch(`/api/anime-catalog?${params.toString()}`);
        const data = await response.json();
        if (!response.ok) throw new Error(data.detail || "Não foi possível carregar o catálogo de animes.");
        if (requestId !== animeCatalogRequestId) return;
        const catalogItems = Array.isArray(data.items) ? data.items : [];
        const normalizedQuery = normalizeSearchTitle(query);
        const matchingItems = query
          ? catalogItems.filter(anime => normalizedQuery && normalizeSearchTitle(anime.title).includes(normalizedQuery))
          : catalogItems;
        const items = !query && !genre ? shuffleItems(matchingItems) : matchingItems;
        animeCatalogItems = append ? animeCatalogItems.concat(items) : items;
        animeCatalogPage = page;
        animeCatalogCyclePages = append ? animeCatalogCyclePages + 1 : 1;
        animeCatalogHasMore = Boolean(data.has_more) && (!query || items.length > 0);
        animeCatalogLoaded = true;
        grid.innerHTML = animeCatalogItems.map(renderAnimeCatalogCard).join("");
        status.textContent = animeCatalogItems.length
          ? `${animeCatalogItems.length} animes${query ? " encontrados" : " em destaque"}${genre ? ` · ${genre}` : ""}.`
          : "Nenhum anime encontrado. Tente outro título.";
      } catch (error) {
        if (requestId !== animeCatalogRequestId) return;
        renderErrorPanel(status, error, {
          title: "Não foi possível carregar os animes",
          message: "Verifique a conexão com a API e tente novamente.",
          compact: true,
          retryLabel: "Tentar novamente",
          retry: () => loadAnimeCatalog(append)
        });
      } finally {
        if (requestId === animeCatalogRequestId) {
          animeCatalogLoading = false;
          updateAnimeCatalogScroll();
        }
      }
    }

    function searchAnimeCatalog(event) {
      event.preventDefault();
      animeCatalogLoaded = false;
      animeCatalogPageOffset = 0;
      animeCatalogCyclePages = 0;
      loadAnimeCatalog(false);
    }

    function loadMoreAnimeCatalog() {
      if (animeCatalogLoading) return;
      const query = document.getElementById("anime-search-input").value.trim();
      const genre = document.getElementById("anime-genre-select").value;
      const recommendationMode = !query && !genre;
      if (recommendationMode && animeCatalogCyclePages > 1
        && (!animeCatalogHasMore || animeCatalogCyclePages >= RECOMMENDATION_PAGES_PER_CYCLE)) {
        animeCatalogPageOffset = nextRecommendationOffset(animeCatalogPageOffset);
        animeCatalogCyclePages = 0;
        document.getElementById("anime-catalog-view").scrollIntoView({ behavior: "smooth", block: "start" });
        loadAnimeCatalog(false);
        return;
      }
      if (!animeCatalogHasMore) return;
      loadAnimeCatalog(true);
    }

    function animeKnownEpisodeCount(anime) {
      const count = Number(anime.episodes);
      if (Number.isInteger(count) && count > 0) return count;
      const nextEpisode = Number(anime.next_episode);
      return Number.isInteger(nextEpisode) && nextEpisode > 1 ? nextEpisode - 1 : 0;
    }

    function renderAnimeEpisodeNumberFallback(page) {
      const anime = currentCatalogAnime;
      const total = anime ? animeKnownEpisodeCount(anime) : 0;
      const list = document.getElementById("anime-episodes-list");
      const status = document.getElementById("anime-episodes-status");
      const pager = document.getElementById("anime-episodes-pager");
      if (!total) {
        list.innerHTML = `<div class="empty-state" style="grid-column:1/-1;">Os dados do catálogo ainda não informam a quantidade de episódios.</div>`;
        status.textContent = "Buscando o guia de episódios...";
        pager.classList.add("hidden");
        return false;
      }

      const pageSize = 100;
      const totalPages = Math.ceil(total / pageSize);
      animeEpisodePage = Math.max(1, Math.min(Number(page) || 1, totalPages));
      animeEpisodeHasNextPage = animeEpisodePage < totalPages;
      const firstEpisode = (animeEpisodePage - 1) * pageSize + 1;
      const lastEpisode = Math.min(total, firstEpisode + pageSize - 1);
      const rows = [];
      for (let number = firstEpisode; number <= lastEpisode; number++) {
        const activeClass = currentAnimeEpisode === number ? " active" : "";
        rows.push(`<article class="anime-episode-row is-clickable${activeClass}" data-ep-num="${number}" onclick="playAnimeEpisode(${number})"><div class="anime-episode-title">Episódio ${number}</div><div class="anime-episode-actions"><span class="anime-episode-meta">Nº ${number}</span><span class="anime-episode-play">▶ Assistir</span></div></article>`);
      }
      list.innerHTML = rows.join("");
      status.textContent = `Exibindo episódios ${firstEpisode}–${lastEpisode} de ${total}. Os títulos e datas aparecem quando o guia externo está disponível.`;
      document.getElementById("anime-episodes-page-label").textContent = `Página ${animeEpisodePage} de ${totalPages}`;
      document.getElementById("anime-episodes-prev").disabled = animeEpisodePage <= 1;
      document.getElementById("anime-episodes-next").disabled = !animeEpisodeHasNextPage;
      pager.classList.toggle("hidden", totalPages <= 1);
      return true;
    }

    function buildMegaPlayUrl(anilistId, epNum, audio) {
      return `https://megaplay.buzz/stream/ani/${encodeURIComponent(anilistId)}/${encodeURIComponent(epNum)}/${encodeURIComponent(audio)}`;
    }

    function markActiveAnimeEpisode() {
      document.querySelectorAll("#anime-episodes-list .anime-episode-row[data-ep-num]").forEach(row => {
        row.classList.toggle("active", Number(row.dataset.epNum) === currentAnimeEpisode);
      });
    }

    let animeStreamRequestId = 0;
    let animeHlsInstance = null;
    let hlsLibraryPromise = null;

    function loadHlsLibrary() {
      if (window.Hls) return Promise.resolve(window.Hls);
      if (hlsLibraryPromise) return hlsLibraryPromise;
      hlsLibraryPromise = new Promise((resolve, reject) => {
        const script = document.createElement("script");
        script.src = "https://cdn.jsdelivr.net/npm/hls.js@1.5.8/dist/hls.min.js";
        script.async = true;
        script.onload = () => window.Hls ? resolve(window.Hls) : reject(new Error("hls.js não ficou disponível."));
        script.onerror = () => reject(new Error("Não foi possível carregar o hls.js."));
        document.head.appendChild(script);
      }).catch(error => { hlsLibraryPromise = null; throw error; });
      return hlsLibraryPromise;
    }

    function destroyAnimeHls() {
      if (animeHlsInstance) {
        try { animeHlsInstance.destroy(); } catch (_) {}
        animeHlsInstance = null;
      }
    }

    function setAnimeEpisodeStatus(text) {
      const status = document.getElementById("anime-episode-player-status");
      status.textContent = text;
      status.classList.remove("hidden");
    }

    async function playAnimeEpisode(epNum) {
      if (!currentCatalogAnime?.id) return;
      const episodeNumber = Number(epNum);
      if (!Number.isInteger(episodeNumber) || episodeNumber < 1) return;

      const audio = document.getElementById("anime-audio-select")?.value || "sub";
      const audioLabel = audio === "dub" ? "dublado" : "legendado";
      const anime = currentCatalogAnime;
      currentAnimeEpisode = episodeNumber;
      currentAnimeEpisodeUrl = buildMegaPlayUrl(anime.id, episodeNumber, audio);
      saveRecentAnimeEpisode(anime, episodeNumber, audio);
      document.getElementById("anime-episode-toolbar").classList.remove("hidden");

      // Limpa o trailer se estiver aberto, para não tocar dois players ao mesmo tempo
      const trailerWrap = document.getElementById("anime-detail-player-wrap");
      if (trailerWrap && !trailerWrap.classList.contains("hidden")) {
        trailerWrap.innerHTML = "";
        trailerWrap.classList.add("hidden");
      }

      markActiveAnimeEpisode();
      const requestId = ++animeStreamRequestId;
      const area = document.getElementById("anime-episode-player-area");
      destroyAnimeHls();
      area.innerHTML = "";
      area.classList.remove("hidden");
      setAnimeEpisodeStatus(`Preparando ep ${episodeNumber} (${audioLabel}) sem anúncios...`);
      area.scrollIntoView({ behavior: "smooth", block: "nearest" });

      try {
        const [response, Hls] = await Promise.all([
          fetch(`/api/anime-stream?anilist_id=${encodeURIComponent(anime.id)}&episode=${episodeNumber}&audio=${audio}`),
          loadHlsLibrary().catch(() => null)
        ]);
        const data = await response.json().catch(() => ({}));
        if (!response.ok) throw new Error(data.detail || `Falha ao extrair o stream (HTTP ${response.status}).`);
        if (requestId !== animeStreamRequestId) return;
        mountNativeAnimePlayer(data, Hls, `${anime.title} — ep ${episodeNumber}`);
        setAnimeEpisodeStatus(`Tocando ep ${episodeNumber} (${audioLabel}) — ${anime.title}. Player nativo, sem pop-ups.`);
      } catch (error) {
        if (requestId !== animeStreamRequestId) return;
        mountAnimeEpisodeIframe(currentAnimeEpisodeUrl);
        setAnimeEpisodeStatus(`Não consegui extrair o stream direto (${error.message}). Usando o player em modo limpo (anti pop-up).`);
      }
    }

    function mountNativeAnimePlayer(data, Hls, title) {
      const area = document.getElementById("anime-episode-player-area");
      area.innerHTML = "";
      const video = document.createElement("video");
      video.className = "anime-episode-player-frame";
      video.controls = true;
      video.autoplay = true;
      video.playsInline = true;
      video.setAttribute("controlsList", "nodownload");
      video.title = title;
      (data.tracks || []).forEach(track => {
        const element = document.createElement("track");
        element.kind = "subtitles";
        element.label = track.label || "Legenda";
        element.src = apiUrl(`/api/hls/segment?url=${encodeURIComponent(track.file)}&referer=${encodeURIComponent(data.referer || "")}`);
        if (track.default) element.default = true;
        video.appendChild(element);
      });
      area.appendChild(video);

      const manifestUrl = apiUrl(`/api/hls/manifest?url=${encodeURIComponent(data.m3u8)}&referer=${encodeURIComponent(data.referer || "")}`);
      if (Hls && Hls.isSupported()) {
        const hls = new Hls({ enableWorker: true });
        animeHlsInstance = hls;
        hls.loadSource(manifestUrl);
        hls.attachMedia(video);
        hls.on(Hls.Events.MANIFEST_PARSED, () => { video.play().catch(() => {}); });
        hls.on(Hls.Events.ERROR, (_, err) => {
          if (!err.fatal) return;
          destroyAnimeHls();
          mountAnimeEpisodeIframe(currentAnimeEpisodeUrl);
          setAnimeEpisodeStatus("O stream direto falhou durante a reprodução. Usando o player em modo limpo (anti pop-up).");
        });
      } else if (video.canPlayType("application/vnd.apple.mpegurl")) {
        video.src = manifestUrl;
      } else {
        mountAnimeEpisodeIframe(currentAnimeEpisodeUrl);
      }
    }

    function mountAnimeEpisodeIframe(url) {
      const area = document.getElementById("anime-episode-player-area");
      destroyAnimeHls();
      area.innerHTML = "";
      area.classList.remove("hidden");

      const iframe = document.createElement("iframe");
      iframe.className = "anime-episode-player-frame";
      // Embed limpo: a página do player passa pelo nosso servidor com proteção anti pop-up.
      // Sem atributo sandbox, porque o player detecta e se recusa a tocar.
      iframe.src = apiUrl(`/api/embed?url=${encodeURIComponent(url)}`);
      iframe.allowFullscreen = true;
      iframe.setAttribute("allow", "autoplay; fullscreen; encrypted-media; picture-in-picture");
      area.appendChild(iframe);
    }

    function reloadAnimeEpisodeIframe() {
      if (currentAnimeEpisode !== null) playAnimeEpisode(currentAnimeEpisode);
    }

    function openAnimeEpisodeInNewTab() {
      if (currentAnimeEpisodeUrl) window.open(currentAnimeEpisodeUrl, "_blank", "noopener");
    }

    function changeAnimeAudio() {
      if (currentAnimeEpisode !== null) playAnimeEpisode(currentAnimeEpisode);
    }

    function openAnimeDetails(anime) {
      currentCatalogAnime = anime;
      saveRecentAnimeHistory(anime);
      animeEpisodePage = 1;
      animeEpisodeRequestId++;
      document.getElementById("anime-catalog-view").classList.add("hidden");
      document.getElementById("anime-details-view").classList.remove("hidden");
      const banner = anime.banner || anime.cover || "";
      const cover = anime.cover || anime.banner || "";
      const genres = Array.isArray(anime.genres) ? anime.genres.slice(0, 6) : [];
      const metadata = [
        animeStatusLabel(anime.status),
        anime.episodes ? `${anime.episodes} episódios` : "Número de episódios não informado",
        anime.year || "",
        anime.score ? `Nota ${(anime.score / 10).toFixed(1)} / 10` : ""
      ].filter(Boolean);
      document.getElementById("anime-detail-content").innerHTML = `
        <article class="anime-detail-hero">
          ${banner ? `<img class="anime-detail-banner" src="${esc(banner)}" alt="" />` : ""}
          <div class="anime-detail-shade"></div>
          <div class="anime-detail-content">
            ${cover ? `<img class="anime-detail-cover" src="${esc(cover)}" alt="Capa de ${esc(anime.title)}" />` : ""}
            <div class="anime-detail-copy">
              <h2>${esc(anime.title)}</h2>
              ${anime.native_title ? `<div class="anime-detail-native">${esc(anime.native_title)}</div>` : ""}
              <div class="pill-row">${metadata.concat(genres).map(item => `<span class="pill">${esc(item)}</span>`).join("")}</div>
              <p class="anime-detail-synopsis">${esc(anime.description || "Sinopse não disponível.")}</p>
              <div class="anime-detail-links">
                <button id="anime-favorite-btn" class="btn btn-sm btn-secondary" type="button" onclick="toggleCurrentAnimeFavorite()">${ico("star")} Favoritar</button>
                <button class="btn btn-sm btn-secondary" type="button" onclick="addCurrentAnimeToCollection()">${ico("folder")} Adicionar à coleção</button>
                ${anime.url ? `<a class="btn btn-sm" href="${esc(anime.url)}" target="_blank" rel="noopener noreferrer">Página do anime</a>` : ""}
                ${anime.mal_id ? `<a class="btn btn-secondary btn-sm" href="https://myanimelist.net/anime/${Number(anime.mal_id)}" target="_blank" rel="noopener noreferrer">Guia de episódios</a>` : ""}
              </div>
            </div>
          </div>
        </article>`;
      const player = document.getElementById("anime-detail-player-wrap");
      updateAnimeShelfButtons();
      if (anime.trailer) {
        player.innerHTML = `<h2 style="margin-bottom:10px;">Trailer oficial</h2><div class="anime-detail-player"><iframe src="${esc(anime.trailer)}" title="Trailer de ${esc(anime.title)}" sandbox="allow-scripts allow-same-origin allow-presentation" allow="autoplay; encrypted-media; picture-in-picture; web-share; fullscreen" allowfullscreen loading="eager"></iframe></div>${anime.trailer_watch_url ? `<a class="anime-mal-link" style="margin-top:10px;" href="${esc(anime.trailer_watch_url)}" target="_blank" rel="noopener noreferrer">Se o player não carregar, abrir trailer no YouTube ↗</a>` : ""}`;
        player.classList.remove("hidden");
      } else {
        player.innerHTML = "";
        player.classList.add("hidden");
      }
      const knownEpisodes = animeKnownEpisodeCount(anime);
      document.getElementById("anime-episodes-heading").textContent = knownEpisodes
        ? `Episódios · ${knownEpisodes}`
        : "Episódios";
      const hasNumberedEpisodes = renderAnimeEpisodeNumberFallback(1);
      if (anime.mal_id) {
        loadAnimeEpisodes(1);
      } else if (hasNumberedEpisodes) {
        document.getElementById("anime-episodes-status").textContent =
          "O guia detalhado não está vinculado a este anime; exibindo a numeração informada pelo catálogo.";
      } else {
        document.getElementById("anime-episodes-status").textContent =
          "Este anime ainda não tem uma contagem de episódios ou guia detalhado disponível.";
      }
      document.getElementById("anime-details-view").scrollIntoView({ block: "start", behavior: "smooth" });
    }

    function closeAnimeDetails() {
      animeEpisodeRequestId++;
      currentAnimeEpisode = null;
      currentAnimeEpisodeUrl = "";
      animeStreamRequestId++;
      destroyAnimeHls();
      const epStatus = document.getElementById("anime-episode-player-status");
      epStatus.textContent = "";
      epStatus.classList.add("hidden");
      const epArea = document.getElementById("anime-episode-player-area");
      epArea.innerHTML = "";
      epArea.classList.add("hidden");
      document.getElementById("anime-details-view").classList.add("hidden");
      document.getElementById("anime-catalog-view").classList.remove("hidden");
      document.getElementById("anime-detail-player-wrap").innerHTML = "";
      currentAnimeEpisode = null;
      currentAnimeEpisodeUrl = "";
      document.getElementById("anime-episode-toolbar").classList.add("hidden");
      document.getElementById("anime-episode-player-status").classList.add("hidden");
      currentCatalogAnime = null;
    }

    async function loadAnimeEpisodes(page) {
      if (!currentCatalogAnime || page < 1) return;
      const anime = currentCatalogAnime;
      const hasFallback = renderAnimeEpisodeNumberFallback(page);
      if (!anime.mal_id) return;
      const requestId = ++animeEpisodeRequestId;
      const status = document.getElementById("anime-episodes-status");
      const list = document.getElementById("anime-episodes-list");
      if (hasFallback) status.textContent = "Carregando títulos e datas dos episódios...";
      else list.innerHTML = "";
      try {
        const response = await fetch(`/api/anime-episodes?mal_id=${Number(anime.mal_id)}&page=${page}`);
        const data = await response.json();
        if (!response.ok) throw new Error(data.detail || "Não foi possível carregar os episódios.");
        if (requestId !== animeEpisodeRequestId || currentCatalogAnime?.id !== anime.id) return;
        animeEpisodePage = Number(data.page) || page;
        animeEpisodeHasNextPage = Boolean(data.has_next_page);
        const episodes = Array.isArray(data.episodes) ? data.episodes : [];
        if (!episodes.length) {
          if (hasFallback) {
            renderAnimeEpisodeNumberFallback(page);
            status.textContent = "O guia externo não listou títulos para esta página; os números de episódios continuam disponíveis.";
          } else {
            list.innerHTML = `<div class="empty-state" style="grid-column:1/-1;">Nenhum episódio listado para este título.</div>`;
            status.textContent = "O guia externo não retornou episódios.";
          }
          document.getElementById("anime-episodes-pager").classList.toggle("hidden", !animeEpisodeHasNextPage);
          document.getElementById("anime-episodes-next").disabled = !animeEpisodeHasNextPage;
          return;
        }
        list.innerHTML = episodes.map(episode => {
          const date = typeof episode.aired === "string" && /^\d{4}-\d{2}-\d{2}/.test(episode.aired)
            ? episode.aired.slice(0, 10).split("-").reverse().join("/")
            : "";
          const title = episode.title || episode.title_japanese || `Episódio ${episode.number}`;
          const episodeNumber = Number(episode.number);
          const activeClass = Number.isInteger(episodeNumber) && currentAnimeEpisode === episodeNumber ? " active" : "";
          return `<article class="anime-episode-row is-clickable${activeClass}" ${Number.isInteger(episodeNumber) ? `data-ep-num="${episodeNumber}" onclick="playAnimeEpisode(${episodeNumber})"` : ""}>
            <div style="min-width:0;"><div class="anime-episode-title">${esc(String(episode.number || ""))}. ${esc(title)}</div>${date ? `<div class="anime-episode-meta">${esc(date)}</div>` : ""}</div>
            <div class="anime-episode-actions">
              ${episode.url ? `<a class="anime-episode-link" href="${esc(episode.url)}" target="_blank" rel="noopener noreferrer" onclick="event.stopPropagation()">Detalhes ↗</a>` : ""}
              ${Number.isInteger(episodeNumber) ? `<span class="anime-episode-play">▶ Assistir</span>` : ""}
            </div>
          </article>`;
        }).join("");
        status.textContent = `${episodes.length} episódio(s) nesta página · dados do MyAnimeList`;
        document.getElementById("anime-episodes-page-label").textContent = `Página ${animeEpisodePage}`;
        document.getElementById("anime-episodes-prev").disabled = animeEpisodePage <= 1;
        document.getElementById("anime-episodes-next").disabled = !animeEpisodeHasNextPage;
        document.getElementById("anime-episodes-pager").classList.toggle("hidden", !episodes.length);
      } catch (error) {
        if (requestId !== animeEpisodeRequestId) return;
        if (hasFallback) {
          status.innerHTML = `O guia externo de títulos/datas não respondeu; os episódios numerados continuam disponíveis. <button class="btn btn-secondary btn-sm" type="button" style="margin-top:8px;" onclick="loadAnimeEpisodes(${page})">Tentar guia novamente</button>`;
        } else {
          renderErrorPanel(status, error, {
            title: "Não foi possível carregar os episódios",
            message: "Tente novamente quando o guia externo estiver disponível.",
            compact: true,
            retryLabel: "Tentar novamente",
            retry: () => loadAnimeEpisodes(page)
          });
        }
      }
    }

    function goHome() {
      switchTab("tab-home");
      setReaderChrome(false);
      disconnectChapterPreviewObserver();
      document.getElementById("details-wrapper").classList.add("hidden");
      loadHomeHistory();
      loadRecentChapterHistory();
      loadHomeRecommendations(true);
      loadHomeLibrary();
    }

    async function doSearch(e) {
      e.preventDefault();
      const genre = document.getElementById("genre-select").value;
      const q = document.getElementById("search-input").value.trim();
      if (!navigator.onLine && (genre || q)) {
        document.getElementById("search-landing").classList.add("hidden");
        document.getElementById("search-empty").classList.add("hidden");
        document.getElementById("results-wrapper").classList.remove("hidden");
        document.getElementById("results-title").textContent = "Pesquisa indisponível";
        document.getElementById("results-count").textContent = "";
        renderErrorPanel(document.getElementById("results-grid"), new Error("Offline"), {
          kind: "offline",
          title: "A pesquisa precisa de conexão",
          message: "Conecte-se para pesquisar obras. Seus downloads e capítulos salvos seguem disponíveis.",
          retryLabel: "Tentar novamente",
          retry: () => genre ? startGenreSearch(genre) : searchText(q)
        });
        return;
      }
      if (genre) {
        startGenreSearch(genre);
        return;
      }
      if (!q) { showSearchLanding(); return; }
      await searchText(q);
    }

    async function searchText(q) {
      const requestId = ++genreSearch.requestId;
      genreSearch.slug = "";
      genreSearch.loading = false;
      document.getElementById("genre-more-wrap").classList.add("hidden");
      const btn = document.getElementById("search-btn");
      btn.disabled = true; btn.textContent = "Buscando...";
      document.getElementById("search-landing").classList.add("hidden");
      document.getElementById("details-wrapper").classList.add("hidden");
      document.getElementById("search-empty").classList.add("hidden");
      try {
        const res = await fetch(`/api/search?q=${encodeURIComponent(q)}&source=all`);
        if (!res.ok) {
          const data = await res.json().catch(() => ({}));
          throw new Error(data.detail || `Falha ao pesquisar (HTTP ${res.status}).`);
        }
        const data = await res.json();
        if (requestId !== genreSearch.requestId) return;
        const rawResults = Array.isArray(data.results) ? data.results : [];
        const normalizedQuery = normalizeSearchTitle(q);
        const results = normalizedQuery
          ? rawResults.filter(item => normalizeSearchTitle(item.titulo).includes(normalizedQuery))
          : [];
        textSearch.query = q;
        textSearch.results = results;
        renderResults(q, results);
      } catch (err) {
        if (requestId === genreSearch.requestId) {
          document.getElementById("search-landing").classList.add("hidden");
          document.getElementById("search-empty").classList.add("hidden");
          document.getElementById("results-wrapper").classList.remove("hidden");
          document.getElementById("results-title").textContent = "Pesquisa indisponível";
          document.getElementById("results-count").textContent = "";
          renderErrorPanel(document.getElementById("results-grid"), err, {
            title: "Não foi possível concluir a pesquisa",
            retryLabel: "Pesquisar novamente",
            retry: () => searchText(q)
          });
        }
      } finally {
        if (requestId === genreSearch.requestId) {
          btn.disabled = false;
          btn.textContent = "Pesquisar";
        }
      }
    }

    function searchGenreChanged() {
      const genre = document.getElementById("genre-select").value;
      const input = document.getElementById("search-input");
      loadMangaRecommendations();
      if (genre) {
        input.value = "";
        input.disabled = true;
        startGenreSearch(genre);
        return;
      }
      input.disabled = false;
      genreSearch.requestId++;
      genreSearch.slug = "";
      genreSearch.loading = false;
      genreSearch.done = true;
      document.getElementById("genre-more-wrap").classList.add("hidden");
      document.getElementById("search-btn").disabled = false;
      document.getElementById("search-btn").textContent = "Pesquisar";
      document.getElementById("genre-more-btn").disabled = false;
      document.getElementById("genre-more-btn").textContent = "Carregar mais";
      if (!input.value.trim()) showSearchLanding();
    }

    function startGenreSearch(genre) {
      const select = document.getElementById("genre-select");
      const option = select.options[select.selectedIndex];
      genreSearch.requestId++;
      genreSearch.slug = genre;
      genreSearch.label = option ? option.textContent : genre;
      genreSearch.page = 0;
      genreSearch.loading = false;
      genreSearch.done = false;
      genreSearch.seen.clear();
      genreSearch.items = [];
      document.getElementById("search-landing").classList.add("hidden");
      document.getElementById("details-wrapper").classList.add("hidden");
      document.getElementById("search-empty").classList.add("hidden");
      document.getElementById("results-wrapper").classList.remove("hidden");
      document.getElementById("results-title").textContent = `Gênero: ${genreSearch.label}`;
      document.getElementById("results-count").textContent = "Carregando...";
      document.getElementById("results-grid").innerHTML = "";
      document.getElementById("genre-more-wrap").classList.add("hidden");
      document.getElementById("genre-more-status").textContent = "";
      loadGenreSearchPage();
    }

    async function loadGenreSearchPage() {
      if (!genreSearch.slug || genreSearch.loading || genreSearch.done) return;
      const requestId = genreSearch.requestId;
      const genre = genreSearch.slug;
      const page = genreSearch.page + 1;
      genreSearch.loading = true;
      const searchButton = document.getElementById("search-btn");
      const moreButton = document.getElementById("genre-more-btn");
      const moreStatus = document.getElementById("genre-more-status");
      moreStatus.textContent = "";
      if (page === 1) {
        searchButton.disabled = true;
        searchButton.textContent = "Carregando...";
      } else {
        moreButton.disabled = true;
        moreButton.textContent = "Carregando...";
      }
      try {
        const response = await fetch(`/api/genre?genre=${encodeURIComponent(genre)}&page=${page}`);
        const data = await response.json();
        if (requestId !== genreSearch.requestId) return;
        if (!response.ok) throw new Error(data.detail || "Não foi possível carregar este gênero.");
        const items = Array.isArray(data.items) ? data.items : [];
        const novos = items.filter(item => item.url && !genreSearch.seen.has(item.url));
        if (page === 1 && !novos.length) {
          genreSearch.done = true;
          renderResults("", [], `Gênero: ${genreSearch.label}`);
          return;
        }
        novos.forEach(item => genreSearch.seen.add(item.url));
        genreSearch.items.push(...novos);
        renderResults("", novos, `Gênero: ${genreSearch.label}`, page > 1);
        genreSearch.page = page;
        genreSearch.done = !data.has_more;
        document.getElementById("genre-more-wrap").classList.toggle("hidden", genreSearch.done);
        moreStatus.textContent = genreSearch.done ? "Fim dos resultados." : "";
      } catch (err) {
        if (requestId !== genreSearch.requestId) return;
        if (page === 1) {
          document.getElementById("genre-more-wrap").classList.add("hidden");
          renderErrorPanel(document.getElementById("results-grid"), err, {
            title: `Não foi possível carregar ${genreSearch.label}`,
            retryLabel: "Tentar novamente",
            retry: () => loadGenreSearchPage()
          });
        } else {
          document.getElementById("genre-more-wrap").classList.remove("hidden");
          moreButton.textContent = "Tentar novamente";
          renderErrorPanel(moreStatus, err, {
            title: "Falha ao carregar mais resultados",
            message: "Seus resultados anteriores continuam disponíveis.",
            compact: true
          });
        }
      } finally {
        if (requestId === genreSearch.requestId) {
          genreSearch.loading = false;
          searchButton.disabled = false;
          searchButton.textContent = "Pesquisar";
          moreButton.disabled = false;
          if (!moreButton.textContent.includes("Tentar novamente")) moreButton.textContent = "Carregar mais";
        }
      }
    }

    function resultCardHtml(item) {
      const ref = item.fonte === "GoMangas" ? "https://gomangas.com/" : "https://mangalivre.to/";
      const imgSrc = item.capa ? proxyUrl(item.capa, ref) : "";
      const genresHtml = (item.generos || []).slice(0, 3).map(g => `<span class="pill">${esc(g)}</span>`).join("");
      return `
        <div class="card" onclick='openManga(${JSON.stringify(item.url)}, ${JSON.stringify(item.fonte)})'>
          <div class="card-thumb">
            ${imgSrc ? `<img src="${imgSrc}" alt="${esc(item.titulo)}" loading="lazy" onerror="this.parentElement.innerHTML='<div class=card-no-img>Sem capa</div>'" />` : `<div class="card-no-img">Sem capa</div>`}
            ${item.nota ? `<span class="rating-tag">${ico("star")} ${esc(item.nota)}</span>` : ""}
          </div>
          <div class="card-body">
            <div class="card-title">${esc(item.titulo)}</div>
            ${item.ultimo_capitulo ? `<div class="card-meta">Último: ${esc(item.ultimo_capitulo)}</div>` : ""}
            ${genresHtml ? `<div class="pill-row">${genresHtml}</div>` : ""}
          </div>
        </div>
      `;
    }

    function renderResults(query, results, title = null, append = false) {
      const wrap = document.getElementById("results-wrapper");
      const grid = document.getElementById("results-grid");
      const empty = document.getElementById("search-empty");
      document.getElementById("search-landing").classList.add("hidden");
      document.getElementById("results-title").textContent = title || `Resultados para "${query}"`;
      if (!results.length && !append) {
        wrap.classList.add("hidden");
        empty.innerHTML = `<div class="empty-illustration">${ERROR_VISUALS.missing.art}</div><strong>Nenhuma obra encontrada</strong><p>Não encontramos resultados para esta busca. Confira o nome ou tente outro termo.</p>`;
        empty.classList.remove("hidden");
        document.getElementById("genre-more-wrap").classList.add("hidden");
        return;
      }
      empty.classList.add("hidden");
      wrap.classList.remove("hidden");
      const cards = results.map(resultCardHtml).join("");
      if (append) grid.insertAdjacentHTML("beforeend", cards);
      else grid.innerHTML = cards;
      document.getElementById("results-count").textContent = `${grid.children.length} obra(s)`;
      if (!append) document.getElementById("genre-more-wrap").classList.add("hidden");
    }

    function restoreSearchResults() {
      document.getElementById("details-wrapper").classList.add("hidden");
      const genre = document.getElementById("genre-select").value;
      const query = document.getElementById("search-input").value.trim();
      if (genre) {
        if (genreSearch.slug !== genre) {
          startGenreSearch(genre);
          return;
        }
        document.getElementById("search-landing").classList.add("hidden");
        if (genreSearch.items.length) {
          renderResults("", genreSearch.items, `Gênero: ${genreSearch.label}`);
          document.getElementById("genre-more-wrap").classList.toggle("hidden", genreSearch.done);
          document.getElementById("genre-more-status").textContent = genreSearch.done ? "Fim dos resultados." : "";
        } else if (genreSearch.loading) {
          document.getElementById("results-wrapper").classList.remove("hidden");
          document.getElementById("search-empty").classList.add("hidden");
        } else if (!genreSearch.done) {
          startGenreSearch(genre);
        } else {
          renderResults("", [], `Gênero: ${genreSearch.label}`);
        }
        return;
      }
      if (query) {
        if (textSearch.query !== query) {
          searchText(query);
        } else {
          renderResults(query, textSearch.results);
        }
        return;
      }
      showSearchLanding();
    }

    function backToResults() {
      disconnectChapterPreviewObserver();
      document.getElementById("details-wrapper").classList.add("hidden");
      if (detailsOrigin === "home") { goHome(); return; }
      restoreSearchResults();
    }

    async function openManga(url, fonte, origin = "search", offlineWork = null) {
      detailsOrigin = origin;
      setReaderChrome(false);
      stopReaderProgressTracking();
      readerTouchStart = null;
      chapterReader.requestId++;
      currentManga = null;
      currentMangaIsOffline = false;
      currentOfflineWork = null;
      switchTab("tab-search", false);
      document.getElementById("search-landing").classList.add("hidden");
      document.getElementById("results-wrapper").classList.add("hidden");
      document.getElementById("search-empty").classList.add("hidden");
      const detailsWrap = document.getElementById("details-wrapper");
      const content = document.getElementById("details-content");
      detailsWrap.classList.remove("hidden");
      content.innerHTML = `<div class="empty-state" style="margin-top: 16px;">Carregando dados da obra...</div>`;
      try {
        let manga;
        let offlineOnly = false;
        try {
          const res = await fetch(`/api/manga?url=${encodeURIComponent(url)}&source=${encodeURIComponent(fonte)}`);
          if (!res.ok) {
            const data = await res.json().catch(() => ({}));
            throw new Error(data.detail || `Falha ao carregar a obra (HTTP ${res.status}).`);
          }
          manga = await res.json();
          offlineOnly = res.headers.get("X-Syndra-Offline") === "1";
        } catch (networkError) {
          const savedWork = await getOfflineWorkRecordByUrl(url);
          if (!savedWork?.manga) throw networkError;
          manga = savedWork.manga;
          offlineOnly = true;
        }
        if (!manga || !manga.titulo) throw new Error("Os detalhes salvos desta obra estão inválidos.");
        await loadHomeLibrary();
        currentManga = manga; chaptersAsc = true;
        currentMangaIsOffline = offlineOnly;
        if (!offlineOnly) {
          try {
            await saveOfflineWorkRecord(manga);
          } catch (error) {
            showToast(`A obra abriu, mas seus detalhes não foram salvos para uso offline: ${error.message}`);
          }
        }
        currentOfflineWork = offlineWork
          ? globalLibraryData.find(obra => normalizeMangaTitle(obra.manga) === normalizeMangaTitle(offlineWork.manga)) || offlineWork
          : findDownloadedManga(manga.titulo);
        filteredChapters = [...(manga.capitulos || [])];
        saveRecentHistory({ titulo: manga.titulo, url: manga.url, fonte: manga.fonte, capa: manga.capa, generos: Array.isArray(manga.generos) ? manga.generos.slice(0, 20) : [], nota: manga.infos?.Nota, ultimo_capitulo: (manga.capitulos || []).slice(-1)[0]?.nome, ts: Date.now() });
        renderDetails(manga);
      } catch (err) {
        renderErrorPanel(content, err, {
          title: "Não foi possível carregar esta obra",
          message: "O conteúdo pode estar temporariamente indisponível. Você pode tentar novamente.",
          retryLabel: "Carregar novamente",
          retry: () => openManga(url, fonte, origin, offlineWork)
        });
      }
    }

    function validateMangaShareTarget(value, source) {
      if (typeof value !== "string" || value.length > 2048) throw new Error("O link da obra é inválido.");
      const domain = source === "GoMangas" ? "gomangas.com" : source === "MangaLivre" ? "mangalivre.to" : "";
      let parsed;
      try {
        parsed = new URL(value);
      } catch (_) {
        throw new Error("O link da obra é inválido.");
      }
      const hostname = parsed.hostname.toLowerCase();
      if (parsed.protocol !== "https:" || !domain || parsed.username || parsed.password ||
          !(hostname === domain || hostname.endsWith(`.${domain}`))) {
        throw new Error("O link não pertence a uma fonte de mangás compatível.");
      }
      return parsed.href;
    }

    function createCurrentMangaShareLink() {
      if (!currentManga) throw new Error("Abra uma obra antes de copiar o link.");
      const sourceUrl = validateMangaShareTarget(currentManga.url, currentManga.fonte);
      const shareUrl = new URL(window.location.href);
      shareUrl.search = "";
      shareUrl.hash = "";
      shareUrl.searchParams.set("obra", sourceUrl);
      shareUrl.searchParams.set("fonte", currentManga.fonte);
      return shareUrl.href;
    }

    async function copyCurrentMangaLink() {
      let shareUrl;
      try {
        shareUrl = createCurrentMangaShareLink();
      } catch (error) {
        showToast(error.message || "Não foi possível criar o link desta obra.");
        return;
      }

      try {
        if (!navigator.clipboard?.writeText) throw new Error("Área de transferência indisponível.");
        await navigator.clipboard.writeText(shareUrl);
      } catch (clipboardError) {
        const field = document.createElement("textarea");
        field.value = shareUrl;
        field.setAttribute("readonly", "");
        field.style.position = "fixed";
        field.style.left = "-9999px";
        field.style.opacity = "0";
        document.body.appendChild(field);
        try {
          field.focus();
          field.select();
          if (!document.execCommand("copy")) throw new Error("O navegador não permitiu copiar o link.");
        } catch (fallbackError) {
          showToast(fallbackError.message || clipboardError.message || "Não foi possível copiar o link da obra.");
          return;
        } finally {
          field.remove();
        }
      }
      showToast("Link da obra copiado.");
    }

    function openSharedMangaFromLocation() {
      const params = new URLSearchParams(window.location.search);
      const sharedUrl = params.get("obra");
      const source = params.get("fonte");
      if (!sharedUrl && !source) return;
      try {
        if (!sharedUrl || !source) throw new Error("Este link compartilhado está incompleto.");
        openManga(validateMangaShareTarget(sharedUrl, source), source, "home");
      } catch (error) {
        showToast(error.message || "Não foi possível abrir o link da obra.");
      }
    }

    function saveRecentHistory(manga) {
      try {
        let history = JSON.parse(localStorage.getItem("manga_recent_history") || "[]");
        history = history.filter(item => item.url !== manga.url);
        history.unshift(manga);
        if (history.length > 24) history = history.slice(0, 24);
        localStorage.setItem("manga_recent_history", JSON.stringify(history));
        if (manga.capa) { const c = JSON.parse(localStorage.getItem("syndra_covers") || "{}"); c[manga.titulo.toLowerCase()] = { capa: manga.capa, fonte: manga.fonte }; localStorage.setItem("syndra_covers", JSON.stringify(c)); }
      } catch(_){}
    }

    function saveRecentAnimeHistory(anime) {
      if (!anime?.id) return;
      const item = {
        kind: "anime",
        id: Number(anime.id),
        titulo: anime.title,
        title: anime.title,
        cover: anime.cover || anime.banner || "",
        banner: anime.banner || anime.cover || "",
        episodes: Number(anime.episodes) || 0,
        anime,
        ts: Date.now()
      };
      try {
        let history = JSON.parse(localStorage.getItem("anime_recent_history") || "[]");
        if (!Array.isArray(history)) history = [];
        history = history.filter(entry => String(entry.id) !== String(item.id));
        history.unshift(item);
        localStorage.setItem("anime_recent_history", JSON.stringify(history.slice(0, 24)));
      } catch (_) {}
    }

    function saveRecentAnimeEpisode(anime, episodeNumber, audio) {
      if (!anime?.id) return;
      const item = {
        kind: "anime",
        id: Number(anime.id),
        titulo: anime.title,
        cover: anime.cover || anime.banner || "",
        episodeNumber: Number(episodeNumber),
        audio: audio === "dub" ? "dub" : "sub",
        anime,
        ts: Date.now()
      };
      try {
        let history = JSON.parse(localStorage.getItem("anime_recent_episodes") || "[]");
        if (!Array.isArray(history)) history = [];
        history = history.filter(entry => String(entry.id) !== String(item.id));
        history.unshift(item);
        localStorage.setItem("anime_recent_episodes", JSON.stringify(history.slice(0, 30)));
      } catch (_) {
        showToast("Não foi possível salvar o progresso do episódio.");
      }
    }

    function getRecentAnimeEpisodeHistory() {
      try {
        const history = JSON.parse(localStorage.getItem("anime_recent_episodes") || "[]");
        return Array.isArray(history)
          ? history.filter(item => item && item.id && item.episodeNumber).sort((a, b) => (Number(b.ts) || 0) - (Number(a.ts) || 0)).slice(0, 30)
          : [];
      } catch (_) { return []; }
    }

    function removeRecentAnimeEpisodeHistory(animeId) {
      try {
        const history = getRecentAnimeEpisodeHistory().filter(item => String(item.id) !== String(animeId));
        localStorage.setItem("anime_recent_episodes", JSON.stringify(history));
      } catch (_) {
        showToast("Não foi possível remover este item do Continue assistindo.");
      }
      loadRecentChapterHistory();
    }

    function resumeRecentAnimeEpisode(anime, episodeNumber, audio) {
      if (!anime?.id) return;
      openAnimeTab();
      openAnimeDetails(anime);
      const audioSelect = document.getElementById("anime-audio-select");
      if (audioSelect) audioSelect.value = audio === "dub" ? "dub" : "sub";
      setTimeout(() => playAnimeEpisode(Number(episodeNumber)), 0);
    }

    function resumeRecentAnimeEpisodeFromHistory(animeId, episodeNumber, audio) {
      const anime = recentAnimeEpisodeById.get(Number(animeId));
      if (anime) resumeRecentAnimeEpisode(anime, episodeNumber, audio);
    }

    function loadRecentHistory() {
      const wrap = document.getElementById("results-wrapper");
      const grid = document.getElementById("results-grid");
      const empty = document.getElementById("search-empty");
      if (!wrap || !grid || !empty) return;
      try {
        const history = JSON.parse(localStorage.getItem("manga_recent_history") || "[]");
        if (!history.length) {
          wrap.classList.add("hidden");
          empty.textContent = "Nenhum histórico recente. Pesquise por uma obra acima!";
          empty.classList.remove("hidden");
          return;
        }
        document.getElementById("results-title").textContent = "Histórico de Acessos Recentes";
        document.getElementById("results-count").textContent = `${history.length} obra(s)`;
        grid.innerHTML = history.map(item => {
          const ref = item.fonte === "GoMangas" ? "https://gomangas.com/" : "https://mangalivre.to/";
          const imgSrc = item.capa ? proxyUrl(item.capa, ref) : "";
          return `
            <div class="card" onclick='openManga(${JSON.stringify(item.url)}, ${JSON.stringify(item.fonte)})'>
              <div class="card-thumb">
                ${imgSrc ? `<img src="${imgSrc}" alt="${esc(item.titulo)}" loading="lazy" onerror="this.parentElement.innerHTML='<div class=card-no-img>Sem capa</div>'" />` : `<div class="card-no-img">Sem capa</div>`}
                ${item.nota ? `<span class="rating-tag">${ico("star")} ${esc(item.nota)}</span>` : ""}
              </div>
              <div class="card-body">
                <div class="card-title">${esc(item.titulo)}</div>
                ${item.ultimo_capitulo ? `<div class="card-meta">Último: ${esc(item.ultimo_capitulo)}</div>` : ""}
              </div>
            </div>
          `;
        }).join("");
        empty.classList.add("hidden");
        wrap.classList.remove("hidden");
      } catch(_){}
    }

    function getCachedCover(name) {
      try {
        const c = JSON.parse(localStorage.getItem("syndra_covers") || "{}");
        const hit = c[(name || "").toLowerCase()];
        if (hit && hit.capa) return proxyUrl(hit.capa, hit.fonte === "GoMangas" ? "https://gomangas.com/" : "https://mangalivre.to/");
      } catch(_){}
      return "";
    }

    async function resolveOfflineCover(name, thumbId) {
      const cached = getCachedCover(name);
      const el = document.getElementById(thumbId);
      if (!el) return;
      if (cached) { el.innerHTML = `<img src="${cached}" alt="${esc(name)}" loading="lazy" />`; return; }
      if (!navigator.onLine) {
        el.innerHTML = `<div class="card-no-img">Sem capa offline</div>`;
        return;
      }
      try {
        const r = await fetch(`/api/search?q=${encodeURIComponent(name)}&source=all`);
        const d = await r.json();
        const hit = (d.results || []).find(x => x.capa);
        if (hit) {
          const c = JSON.parse(localStorage.getItem("syndra_covers") || "{}");
          c[name.toLowerCase()] = { capa: hit.capa, fonte: hit.fonte };
          localStorage.setItem("syndra_covers", JSON.stringify(c));
          const ref = hit.fonte === "GoMangas" ? "https://gomangas.com/" : "https://mangalivre.to/";
          const elNow = document.getElementById(thumbId);
          if (elNow) elNow.innerHTML = `<img src="${proxyUrl(hit.capa, ref)}" alt="${esc(name)}" loading="lazy" />`;
        }
      } catch(_){}
    }

    function renderOfflineGrid(containerId, prefix) {
      const container = document.getElementById(containerId);
      if (!container) return;
      if (!globalLibraryData.length) { container.innerHTML = `<div class="empty-state" style="grid-column:1/-1;">Nenhum mang\u00e1 baixado ainda.</div>`; return; }
      container.innerHTML = globalLibraryData.map((obra, idx) => {
        const tid = `off-thumb-${prefix}-${idx}`;
        const coverUrl = obra.cover ? localApiUrl(`/api/file?path=${encodeURIComponent(obra.cover)}`) : getCachedCover(obra.manga);
        if (!coverUrl) setTimeout(() => resolveOfflineCover(obra.manga, tid), 50);
        return `<div class="card" onclick="openOfflineManga(${idx})"><div class="card-thumb" id="${tid}">${coverUrl ? `<img src="${coverUrl}" alt="${esc(obra.manga)}" loading="lazy" />` : `<div class="card-no-img">Buscando capa...</div>`}<span class="source-tag source-offline">Offline</span></div><div class="card-body"><div class="card-title">${esc(obra.manga)} <span style="font-size:0.82em;color:var(--muted);font-weight:500;">(Offline)</span></div><div class="card-meta">${obra.items.length} cap\u00edtulo(s)</div><button class="btn btn-danger btn-sm" type="button" data-delete-offline-path="${esc(obra.manga)}" data-delete-offline-label="${esc(obra.manga)}" onclick="event.stopPropagation();deleteOfflineFromButton(this)">Apagar download</button></div></div>`;
      }).join("");
    }

    function loadHomeLibrary() {
      if (homeLibraryRequest) return homeLibraryRequest;
      homeLibraryRequest = fetchOfflineLibrary().then(library => {
        globalLibraryData = library;
        renderOfflineGrid("home-library-grid", "h");
        loadHomeHistory();
        loadRecentChapterHistory();
        return globalLibraryData;
      }).catch(err => {
        renderErrorPanel("home-library-grid", err, {
          title: "Não foi possível abrir sua Biblioteca",
          message: "Os dados não estão disponíveis neste dispositivo. Verifique o armazenamento ou tente novamente.",
          compact: true,
          retryLabel: "Tentar novamente",
          retry: () => loadHomeLibrary()
        });
        return globalLibraryData;
      }).finally(() => { homeLibraryRequest = null; });
      return homeLibraryRequest;
    }

    function normalizeMangaTitle(value) {
      return String(value || "").normalize("NFD").replace(/[\u0300-\u036f]/g, "").toLowerCase().replace(/[^a-z0-9]/g, "");
    }

    function normalizeSearchTitle(value) {
      return String(value || "").normalize("NFKD").replace(/[\u0300-\u036f]/g, "").toLowerCase().replace(/[^a-z0-9\u0080-\uFFFF]/g, "");
    }

    const recommendationGenreDefinitions = [
      { key: "aventura", label: "Aventura", manga: "aventura", anime: "Adventure", aliases: ["adventure"] },
      { key: "acao", label: "Ação", manga: "acao", anime: "Action", aliases: ["action"] },
      { key: "boys-love", label: "Boys' Love", manga: "boys-love", anime: "Boys' Love", aliases: ["boyslove", "yaoi"] },
      { key: "comedia", label: "Comédia", manga: "comedia", anime: "Comedy", aliases: ["comedy"] },
      { key: "crime", label: "Crime", manga: "crime", anime: "Crime", aliases: [] },
      { key: "drama", label: "Drama", manga: "drama", anime: "Drama", aliases: ["tragedia", "tragedy"] },
      { key: "ecchi", label: "Ecchi", manga: "ecchi", anime: "Ecchi", aliases: [] },
      { key: "esportes", label: "Esportes", manga: "esportes", anime: "Sports", aliases: ["sport", "sports"] },
      { key: "fantasia", label: "Fantasia", manga: "fantasia", anime: "Fantasy", aliases: ["fantasy"] },
      { key: "ficcao-cientifica", label: "Ficção científica", manga: "ficcao-cientifica", anime: "Sci-Fi", aliases: ["scifi", "sciencefiction"] },
      { key: "mahou-shoujo", label: "Garotas mágicas", manga: "mahou-shoujo", anime: "Mahou Shoujo", aliases: ["magicalgirl"] },
      { key: "girls-love", label: "Girls' Love", manga: "girls-love", anime: "Girls' Love", aliases: ["girlslove", "yuri"] },
      { key: "hentai", label: "Hentai", manga: "hentai", anime: "Hentai", aliases: [] },
      { key: "historico", label: "Histórico", manga: "historico", anime: "Historical", aliases: ["historical", "history"] },
      { key: "isekai", label: "Isekai", manga: "isekai", anime: "Fantasy", aliases: [] },
      { key: "mecha", label: "Mecha", manga: "mecha", anime: "Mecha", aliases: [] },
      { key: "misterio", label: "Mistério", manga: "misterio", anime: "Mystery", aliases: ["mystery", "mistery"] },
      { key: "medico", label: "Médico", manga: "medico", anime: "Medical", aliases: ["medical"] },
      { key: "musica", label: "Música", manga: "musica", anime: "Music", aliases: ["music"] },
      { key: "psicologico", label: "Psicológico", manga: "psicologico", anime: "Psychological", aliases: ["psychological"] },
      { key: "romance", label: "Romance", manga: "romance", anime: "Romance", aliases: [] },
      { key: "slice-of-life", label: "Slice of Life", manga: "slice-of-life", anime: "Slice of Life", aliases: ["sliceoflife"] },
      { key: "sobrenatural", label: "Sobrenatural", manga: "sobrenatural", anime: "Supernatural", aliases: ["supernatural"] },
      { key: "super-herois", label: "Super-heróis", manga: "super-herois", anime: "Superhero", aliases: ["superhero", "superheroes"] },
      { key: "suspense", label: "Suspense", manga: "suspense", anime: "Thriller", aliases: ["thriller"] },
      { key: "terror", label: "Terror", manga: "terror", anime: "Horror", aliases: ["horror"] }
    ];
    const recommendationGenreByAlias = new Map();
    recommendationGenreDefinitions.forEach(genre => {
      [genre.key, genre.manga, genre.anime, genre.label, ...(genre.aliases || [])].forEach(alias => {
        recommendationGenreByAlias.set(normalizeSearchTitle(alias), genre.key);
      });
    });
    const recommendationSourceCache = new Map();
    const recommendationPanelState = {
      home: { requestId: 0, loading: false, loaded: false },
      manga: { requestId: 0, loading: false, loaded: false },
      anime: { requestId: 0, loading: false, loaded: false }
    };

    function canonicalRecommendationGenre(value) {
      const normalized = normalizeSearchTitle(value);
      const exact = recommendationGenreByAlias.get(normalized);
      if (exact) return exact;
      for (const [alias, key] of recommendationGenreByAlias) {
        if (alias.length >= 6 && normalized.includes(alias)) return key;
      }
      return "";
    }

    function recommendationRecencyWeight(timestamp) {
      const ts = Number(timestamp);
      if (!Number.isFinite(ts) || ts <= 0) return 0.65;
      const ageDays = Math.max(0, (Date.now() - ts) / 86400000);
      return Math.max(0.25, Math.exp(-ageDays / 120));
    }

    function recommendationShelfItems() {
      const byKey = new Map();
      const addItems = items => (Array.isArray(items) ? items : []).forEach(item => {
        if (!item || !item.media_type || !item.url) return;
        const key = `${item.media_type}:${item.url}`;
        byKey.set(key, item);
      });
      addItems(shelfData.items);
      try {
        addItems(readShelfData().items);
      } catch (error) {
        console.warn("A Estante não pôde ser usada para personalizar recomendações.", error);
      }
      return [...byKey.values()];
    }

    function recommendationMangaKey(item) {
      return normalizeRecommendationUrl(item?.url || item?.mangaUrl);
    }

    function normalizeRecommendationUrl(value) {
      if (!value) return "";
      try {
        const parsed = new URL(value);
        return `${parsed.hostname.toLowerCase().replace(/^www\./, "")}${parsed.pathname.toLowerCase().replace(/\/+$/, "")}`;
      } catch (_) {
        return String(value).trim().toLowerCase().replace(/\/+$/, "");
      }
    }

    function recommendationAnimeId(item) {
      const anime = item?.anime || item;
      const id = Number(item?.id || anime?.id);
      if (Number.isSafeInteger(id) && id > 0) return id;
      try {
        const path = new URL(item?.url || "").pathname.split("/").filter(Boolean);
        const parsedId = Number(path[0] === "anime" ? path[1] : 0);
        return Number.isSafeInteger(parsedId) && parsedId > 0 ? parsedId : 0;
      } catch (_) {
        return 0;
      }
    }

    function buildRecommendationProfile() {
      const profile = {
        scores: new Map(),
        excludedMangaUrls: new Set(),
        excludedMangaTitles: new Set(),
        excludedAnimeIds: new Set()
      };
      const addGenres = (genres, weight) => {
        (Array.isArray(genres) ? genres : []).forEach(value => {
          const key = canonicalRecommendationGenre(value);
          if (key) profile.scores.set(key, (profile.scores.get(key) || 0) + weight);
        });
      };
      const excludeManga = item => {
        const url = recommendationMangaKey(item);
        const title = normalizeMangaTitle(item?.titulo || item?.title);
        if (url) profile.excludedMangaUrls.add(url);
        if (title) profile.excludedMangaTitles.add(title);
      };
      const history = getHistory();
      const mangaMetadata = history.filter(item => item.kind === "manga");
      const animeMetadata = history.filter(item => item.kind === "anime");

      mangaMetadata.forEach(item => {
        addGenres(item.generos, 2.2 * recommendationRecencyWeight(item.ts));
        excludeManga(item);
      });
      getRecentChapterHistory().forEach(item => {
        addGenres(item.generos, 3.2 * recommendationRecencyWeight(item.ts));
        excludeManga(item);
      });
      animeMetadata.forEach(item => {
        const anime = item.anime || item;
        addGenres(anime.genres || item.genres, 2.2 * recommendationRecencyWeight(item.ts));
        const id = recommendationAnimeId(item);
        if (id) profile.excludedAnimeIds.add(id);
      });
      getRecentAnimeEpisodeHistory().forEach(item => {
        const anime = item.anime || item;
        addGenres(anime.genres || item.genres, 3.2 * recommendationRecencyWeight(item.ts));
        const id = recommendationAnimeId(item);
        if (id) profile.excludedAnimeIds.add(id);
      });

      const historyGenresFor = item => {
        const title = normalizeMangaTitle(item.title || item.titulo);
        if (item.media_type === "manga") {
          const match = mangaMetadata.find(entry =>
            recommendationMangaKey(entry) === recommendationMangaKey(item) ||
            normalizeMangaTitle(entry.titulo) === title
          );
          return item.genres?.length ? item.genres : match?.generos || [];
        }
        const id = recommendationAnimeId(item);
        const match = animeMetadata.find(entry => recommendationAnimeId(entry) === id) ||
          getRecentAnimeEpisodeHistory().find(entry => recommendationAnimeId(entry) === id);
        return item.genres?.length ? item.genres : (match?.anime || match)?.genres || [];
      };
      recommendationShelfItems().forEach(item => {
        if (!item.favorite && !(item.collection_ids || []).length) return;
        const genres = historyGenresFor(item);
        const weight = item.favorite ? 5 : 1.4;
        addGenres(genres, weight);
        if (item.media_type === "manga") excludeManga(item);
        else {
          const id = recommendationAnimeId(item);
          if (id) profile.excludedAnimeIds.add(id);
        }
      });
      return profile;
    }

    function topRecommendationGenres(profile, mediaType, limit = 3) {
      return recommendationGenreDefinitions
        .filter(genre => mediaType === "manga" ? genre.manga : genre.anime)
        .map(genre => ({ ...genre, score: profile.scores.get(genre.key) || 0 }))
        .filter(genre => genre.score > 0)
        .sort((a, b) => b.score - a.score)
        .slice(0, limit);
    }

    function loadRecommendationSource(mediaType, genre) {
      const sourceGenre = genre ? (mediaType === "manga" ? genre.manga : genre.anime) : "popular";
      const key = `${mediaType}:${String(sourceGenre).toLowerCase()}`;
      if (recommendationSourceCache.has(key)) return recommendationSourceCache.get(key);
      const url = mediaType === "manga"
        ? genre
          ? `/api/genre?genre=${encodeURIComponent(genre.manga)}&page=1`
          : "/api/discover?page=1&order=popular"
        : genre
          ? `/api/anime-catalog?page=1&genre=${encodeURIComponent(genre.anime)}`
          : "/api/anime-catalog?page=1";
      const request = (async () => {
        const response = await fetch(url);
        const data = await response.json().catch(() => ({}));
        if (!response.ok) throw new Error(data.detail || `Falha ao carregar recomendações (HTTP ${response.status}).`);
        if (!Array.isArray(data.items)) throw new Error("A resposta de recomendações veio em formato inválido.");
        return data.items;
      })();
      recommendationSourceCache.set(key, request);
      request.catch(() => {
        if (recommendationSourceCache.get(key) === request) recommendationSourceCache.delete(key);
      });
      return request;
    }

    async function fetchRecommendationCandidates(mediaType, profile, limit = 6) {
      const interests = topRecommendationGenres(profile, mediaType);
      const sources = interests.length ? interests : [null];
      const settled = await Promise.allSettled(sources.map(genre => loadRecommendationSource(mediaType, genre)));
      const failures = settled.filter(result => result.status === "rejected").length;
      if (failures === settled.length) throw settled[0].reason;
      const candidates = new Map();
      settled.forEach((result, index) => {
        if (result.status !== "fulfilled") return;
        const sourceGenre = interests[index] || null;
        result.value.forEach(item => {
          if (!item || typeof item !== "object") return;
          const title = mediaType === "manga" ? item.titulo : item.title;
          const identity = mediaType === "manga"
            ? recommendationMangaKey(item) || normalizeMangaTitle(title)
            : String(Number(item.id) || "");
          if (!identity || !title) return;
          if (mediaType === "manga") {
            if (profile.excludedMangaUrls.has(recommendationMangaKey(item)) ||
                profile.excludedMangaTitles.has(normalizeMangaTitle(title))) return;
          } else if (profile.excludedAnimeIds.has(Number(item.id))) return;

          let candidate = candidates.get(identity);
          if (!candidate) {
            candidate = { item: { ...item }, matched: new Set() };
            candidates.set(identity, candidate);
          }
          if (sourceGenre) candidate.matched.add(sourceGenre.key);
          const itemGenres = mediaType === "manga" ? item.generos : item.genres;
          (Array.isArray(itemGenres) ? itemGenres : []).forEach(value => {
            const key = canonicalRecommendationGenre(value);
            if (key && profile.scores.has(key)) candidate.matched.add(key);
          });
        });
      });
      const ranked = [...candidates.values()].map(candidate => {
        const matches = [...candidate.matched].sort((a, b) => (profile.scores.get(b) || 0) - (profile.scores.get(a) || 0));
        const labels = matches.slice(0, 2).map(key => recommendationGenreDefinitions.find(genre => genre.key === key)?.label).filter(Boolean);
        const item = candidate.item;
        item.recommendationScore = matches.reduce((sum, key) => sum + (profile.scores.get(key) || 0), 0);
        item.recommendationReason = labels.length ? `Porque você curte ${labels.join(" e ")}` : "Em alta para você";
        if (mediaType === "manga" && matches.length && (!Array.isArray(item.generos) || !item.generos.length)) {
          item.generos = labels;
        }
        return item;
      });
      ranked.sort((a, b) => b.recommendationScore - a.recommendationScore || Math.random() - 0.5);
      return { items: ranked.slice(0, limit), failures };
    }

    function clearRecommendationGrid(grid) {
      grid.querySelectorAll(".dcard[data-obs]").forEach(card => briefObserver.unobserve(card));
      grid.innerHTML = "";
    }

    function renderRecommendationItems(grid, items) {
      grid.innerHTML = items.map(item => {
        if (item.kind === "anime") {
          homeAnimeById[item.id] = item;
          return homeAnimeCardHtml(item);
        }
        feedItems[item.url] = item;
        return discoverCardHtml(item);
      }).join("");
      grid.querySelectorAll(".dcard[data-url]:not([data-obs])").forEach(card => {
        card.dataset.obs = "1";
        briefObserver.observe(card);
      });
    }

    async function loadPersonalizedRecommendations(target, force = false) {
      const config = {
        home: ["home-recommendations-block", "home-recommendations-grid", "home-recommendations-status"],
        manga: ["manga-recommendations-block", "manga-recommendations-grid", "manga-recommendations-status"],
        anime: ["anime-recommendations-block", "anime-recommendations-grid", "anime-recommendations-status"]
      }[target];
      if (!config) return;
      const state = recommendationPanelState[target];
      const block = document.getElementById(config[0]);
      const grid = document.getElementById(config[1]);
      const status = document.getElementById(config[2]);
      if (target === "anime" &&
          (document.getElementById("anime-search-input").value.trim() || document.getElementById("anime-genre-select").value)) {
        state.requestId++;
        state.loading = false;
        block.classList.add("hidden");
        return;
      }
      block.classList.remove("hidden");
      if (state.loading || (state.loaded && !force)) return;
      const requestId = ++state.requestId;
      state.loading = true;
      state.loaded = false;
      clearRecommendationGrid(grid);
      status.textContent = "Preparando sugestões com base no que você acompanha...";
      try {
        const profile = buildRecommendationProfile();
        const mediaTypes = target === "home" ? ["manga", "anime"] : [target];
        const settledResults = await Promise.allSettled(mediaTypes.map(mediaType =>
          fetchRecommendationCandidates(mediaType, profile, target === "home" ? 4 : 6)
        ));
        if (settledResults.every(result => result.status === "rejected")) throw settledResults[0].reason;
        const results = settledResults.map(result => result.status === "fulfilled"
          ? result.value
          : { items: [], failures: 1 });
        if (requestId !== state.requestId) return;
        let items;
        if (target === "home") {
          const mangaItems = results[0].items;
          const animeItems = results[1].items.map(item => ({ ...item, kind: "anime" }));
          items = [];
          for (let index = 0; index < Math.max(mangaItems.length, animeItems.length); index++) {
            if (mangaItems[index]) items.push(mangaItems[index]);
            if (animeItems[index]) items.push(animeItems[index]);
          }
        } else {
          items = results[0].items.map(item => target === "anime" ? { ...item, kind: "anime" } : item);
        }
        renderRecommendationItems(grid, items);
        const interests = [...profile.scores.entries()]
          .sort((a, b) => b[1] - a[1])
          .slice(0, 3)
          .map(([key]) => recommendationGenreDefinitions.find(genre => genre.key === key)?.label)
          .filter(Boolean);
        const failedSources = results.reduce((sum, result) => sum + result.failures, 0);
        status.textContent = failedSources
          ? "Algumas categorias não responderam; exibindo as sugestões disponíveis."
          : interests.length
            ? `Com base em: ${interests.join(" · ")}.`
            : "Sugestões populares para você começar.";
        if (!items.length) {
          status.textContent = interests.length
            ? "Ainda não encontramos novas obras desses gêneros. Continue explorando para refinar suas sugestões."
            : "Não há sugestões disponíveis neste momento.";
        }
        state.loaded = true;
      } catch (error) {
        if (requestId !== state.requestId) return;
        renderErrorPanel(status, error, {
          title: "Não foi possível carregar as recomendações",
          message: "Tente novamente quando o catálogo estiver disponível.",
          compact: true,
          retryLabel: "Tentar novamente",
          retry: () => loadPersonalizedRecommendations(target, true)
        });
      } finally {
        if (requestId === state.requestId) state.loading = false;
      }
    }

    function loadHomeRecommendations(force = false) {
      return loadPersonalizedRecommendations("home", force);
    }

    function loadMangaRecommendations(force = false) {
      if (document.getElementById("search-input").value.trim() || document.getElementById("genre-select").value) {
        const state = recommendationPanelState.manga;
        state.requestId++;
        state.loading = false;
        document.getElementById("manga-recommendations-block").classList.add("hidden");
        return;
      }
      return loadPersonalizedRecommendations("manga", force);
    }

    function loadAnimeRecommendations(force = false) {
      return loadPersonalizedRecommendations("anime", force);
    }

    function openOfflineDatabase() {
      if (!("indexedDB" in window)) return Promise.reject(new Error("O armazenamento offline não é compatível com este navegador."));
      if (!offlineDbPromise) {
        offlineDbPromise = new Promise((resolve, reject) => {
          const request = indexedDB.open(OFFLINE_DB_NAME, 1);
          request.onupgradeneeded = () => {
            const database = request.result;
            if (!database.objectStoreNames.contains("works")) database.createObjectStore("works", { keyPath: "url" });
            if (!database.objectStoreNames.contains("state")) database.createObjectStore("state", { keyPath: "key" });
          };
          request.onsuccess = () => {
            request.result.onversionchange = () => {
              request.result.close();
              offlineDbPromise = null;
            };
            resolve(request.result);
          };
          request.onerror = () => reject(request.error || new Error("Não foi possível abrir o armazenamento offline."));
          request.onblocked = () => reject(new Error("Feche outras abas do Syndra para atualizar o armazenamento offline."));
        }).catch(error => {
          offlineDbPromise = null;
          throw error;
        });
      }
      return offlineDbPromise;
    }

    async function offlineDbRequest(storeName, mode, action) {
      const database = await openOfflineDatabase();
      return new Promise((resolve, reject) => {
        const transaction = database.transaction(storeName, mode);
        let request;
        try {
          request = action(transaction.objectStore(storeName));
        } catch (error) {
          reject(error);
          return;
        }
        request.onerror = () => reject(request.error || new Error("Falha ao acessar os dados offline."));
        transaction.oncomplete = () => resolve(request.result);
        transaction.onerror = () => reject(transaction.error || new Error("Falha ao salvar os dados offline."));
        transaction.onabort = () => reject(transaction.error || new Error("A gravação offline foi cancelada."));
      });
    }

    function saveOfflineWorkRecord(manga) {
      if (!manga || !manga.url || !manga.titulo || !["GoMangas", "MangaLivre"].includes(manga.fonte)) {
        return Promise.reject(new Error("Os detalhes desta obra não podem ser salvos para uso offline."));
      }
      return offlineDbRequest("works", "readwrite", store => store.put({
        url: manga.url,
        title: manga.titulo,
        source: manga.fonte,
        manga,
        savedAt: Date.now()
      }));
    }

    async function getOfflineWorkRecordByUrl(url) {
      return offlineDbRequest("works", "readonly", store => store.get(url));
    }

    async function getOfflineWorkRecordByTitle(title) {
      const records = await offlineDbRequest("works", "readonly", store => store.getAll());
      const key = normalizeMangaTitle(title);
      if (!key) return null;
      return records.find(record => normalizeMangaTitle(record.title) === key) ||
        records.find(record => {
          const candidate = normalizeMangaTitle(record.title);
          return key.length >= 5 && candidate.length >= 5 && (candidate.includes(key) || key.includes(candidate));
        }) || null;
    }

    function saveOfflineLibrarySnapshot(library) {
      return offlineDbRequest("state", "readwrite", store => store.put({
        key: "downloads",
        library,
        savedAt: Date.now()
      }));
    }

    async function getOfflineLibrarySnapshot() {
      const snapshot = await offlineDbRequest("state", "readonly", store => store.get("downloads"));
      return Array.isArray(snapshot?.library) ? snapshot.library : null;
    }

    async function fetchOfflineLibrary() {
      try {
        const response = await fetch("/api/library");
        if (!response.ok) throw new Error("Não foi possível carregar os downloads.");
        const data = await response.json();
        const remoteLibrary = Array.isArray(data.library) ? data.library : [];
        const savedLibrary = await getOfflineLibrarySnapshot() || [];
        const byTitle = new Map(savedLibrary.map(obra => [normalizeMangaTitle(obra.manga), obra]));
        remoteLibrary.forEach(obra => {
          const key = normalizeMangaTitle(obra.manga);
          if (!key) return;
          const saved = byTitle.get(key);
          if (!saved) {
            byTitle.set(key, obra);
            return;
          }
          const items = new Map((saved.items || []).map(item => [item.rel_path, item]));
          (obra.items || []).forEach(item => items.set(item.rel_path, { ...items.get(item.rel_path), ...item }));
          byTitle.set(key, { ...saved, ...obra, cover: obra.cover || saved.cover, items: [...items.values()] });
        });
        const library = [...byTitle.values()];
        await saveOfflineLibrarySnapshot(library);
        return library;
      } catch (networkError) {
        const snapshot = await getOfflineLibrarySnapshot();
        if (snapshot) return snapshot;
        throw networkError;
      }
    }

    async function findOnlineMangaMatch(title) {
      const response = await fetch(`/api/search?q=${encodeURIComponent(title)}&source=all`);
      if (!response.ok) throw new Error("Falha ao localizar a obra nas fontes.");
      const data = await response.json();
      const results = Array.isArray(data.results) ? data.results : [];
      const key = normalizeMangaTitle(title);
      return results.find(item => normalizeMangaTitle(item.titulo) === key) || results.find(item => {
        const candidate = normalizeMangaTitle(item.titulo);
        return candidate.length >= 5 && key.length >= 5 && (candidate.includes(key) || key.includes(candidate));
      }) || null;
    }

    async function ensureOfflineWorkDetails(title) {
      if (await getOfflineWorkRecordByTitle(title)) return;
      const match = await findOnlineMangaMatch(title);
      if (!match) throw new Error("Detalhes da obra não encontrados para leitura offline.");
      const response = await fetch(`/api/manga?url=${encodeURIComponent(match.url)}&source=${encodeURIComponent(match.fonte)}`);
      if (!response.ok) throw new Error("Não foi possível salvar os detalhes da obra para leitura offline.");
      await saveOfflineWorkRecord(await response.json());
    }

    async function cacheOfflineFile(path) {
      if (!("caches" in window)) throw new Error("O cache offline não é compatível com este navegador.");
      const route = `/api/file?path=${encodeURIComponent(path)}`;
      const url = new URL(apiUrl(route), window.location.href);
      const localUrl = new URL(localApiUrl(route), window.location.href);
      const cache = await caches.open(OFFLINE_FILE_CACHE_NAME);
      const cached = await cache.match(localUrl.href) || await cache.match(url.href);
      if (cached) {
        if (url.href !== localUrl.href && !(await cache.match(localUrl.href))) {
          await cache.put(localUrl.href, cached.clone());
        }
        return false;
      }
      const response = await fetch(url.href);
      if (!response.ok) throw new Error(`Não foi possível salvar ${path} para uso offline.`);
      await cache.put(localUrl.href, response.clone());
      return true;
    }

    async function openOfflineFile(event, path, download = false) {
      event.preventDefault();
      event.stopPropagation();
      const fileName = String(path).split(/[\\/]/).pop() || "download";
      let fileHandle = null;
      if (download && typeof window.showSaveFilePicker === "function") {
        const extension = fileName.toLowerCase().endsWith(".zip") ? ".zip" : ".pdf";
        const mimeType = extension === ".zip" ? "application/zip" : "application/pdf";
        try {
          fileHandle = await window.showSaveFilePicker({
            suggestedName: `Syndra - ${fileName}`,
            types: [{ description: extension === ".zip" ? "Arquivo ZIP" : "Documento PDF", accept: { [mimeType]: [extension] } }]
          });
        } catch (error) {
          if (error.name === "AbortError") return;
          showToast(error.message || "Não foi possível abrir o seletor de local.");
          return;
        }
      }
      const popup = download ? null : window.open("about:blank", "_blank");
      if (!download && !popup) {
        showToast("Permita a abertura de novas abas para visualizar este arquivo.");
        return;
      }
      if (popup) {
        popup.opener = null;
        popup.document.title = "Abrindo arquivo...";
        popup.document.body.textContent = "Carregando o arquivo salvo neste dispositivo...";
      }

      try {
        const route = `/api/file?path=${encodeURIComponent(path)}`;
        const url = new URL(apiUrl(route), window.location.href);
        const localUrl = new URL(localApiUrl(route), window.location.href);
        let response = null;
        let cache = null;
        if ("caches" in window) {
          cache = await caches.open(OFFLINE_FILE_CACHE_NAME);
          response = await cache.match(url.href) || await cache.match(localUrl.href);
        }
        if (!response && navigator.onLine) {
          response = await fetch(url.href);
          if (!response.ok) throw new Error(`O servidor não encontrou este arquivo (HTTP ${response.status}).`);
          if (cache) {
            try {
              await cache.put(localUrl.href, response.clone());
            } catch (cacheError) {
              console.warn("O arquivo abriu, mas não pôde ser salvo para uso offline.", cacheError);
            }
          }
        }
        if (!response || !response.ok) {
          throw new Error("Este arquivo não está salvo neste dispositivo. Conecte-se ao Syndra para abri-lo.");
        }

        const fileBlob = await response.blob();
        if (download) {
          if (fileHandle) {
            const writable = await fileHandle.createWritable();
            await writable.write(fileBlob);
            await writable.close();
            showToast(`${fileName} salvo no dispositivo.`);
            return;
          }
          const objectUrl = URL.createObjectURL(fileBlob);
          const link = document.createElement("a");
          link.href = objectUrl;
          link.download = `Syndra - ${fileName}`;
          document.body.appendChild(link);
          link.click();
          link.remove();
          setTimeout(() => URL.revokeObjectURL(objectUrl), 60000);
          showToast("Arquivo enviado para os downloads do navegador.");
          return;
        }

        const objectUrl = URL.createObjectURL(fileBlob);
        popup.location.replace(objectUrl);
        const cleanup = setInterval(() => {
          if (popup.closed) {
            clearInterval(cleanup);
            URL.revokeObjectURL(objectUrl);
          }
        }, 5000);
      } catch (error) {
        if (popup && !popup.closed) {
          popup.document.title = "Arquivo indisponível";
          popup.document.body.textContent = error.message || "Não foi possível abrir o arquivo.";
        } else {
          showToast(error.message || "Não foi possível abrir o arquivo.");
        }
      }
    }

    async function cacheOfflineChapterPages(path) {
      const route = `/api/offline-chapter-pages?path=${encodeURIComponent(path)}`;
      const url = new URL(apiUrl(route), window.location.href);
      const localUrl = new URL(localApiUrl(route), window.location.href);
      const response = await fetch(url.href);
      if (!response.ok) throw new Error(`Não foi possível preparar as páginas de ${path}.`);
      const data = await response.json();
      if (!Array.isArray(data.pages) || !data.pages.length) throw new Error(`Nenhuma página encontrada em ${path}.`);
      if ("caches" in window) {
        const cache = await caches.open(OFFLINE_API_CACHE_NAME);
        await cache.put(localUrl.href, new Response(JSON.stringify(data), {
          headers: { "Content-Type": "application/json; charset=utf-8" }
        }));
      }
      return data.pages;
    }

    async function getCachedOfflineChapterPages(path) {
      if (!("caches" in window)) return null;
      const route = `/api/offline-chapter-pages?path=${encodeURIComponent(path)}`;
      const cache = await caches.open(OFFLINE_API_CACHE_NAME);
      const response = await cache.match(localApiUrl(route));
      if (!response) return null;
      const data = await response.json();
      return Array.isArray(data.pages) && data.pages.length ? data : null;
    }

    async function cacheOfflineLibraryWork(obra) {
      if (!obra || !Array.isArray(obra.items)) throw new Error("A lista de arquivos offline está inválida.");
      if (!("caches" in window)) throw new Error("O armazenamento de arquivos offline não é compatível com este navegador.");
      if (navigator.storage?.persist) await navigator.storage.persist();
      const paths = new Set();
      for (const item of obra.items) {
        if (item.cover) paths.add(item.cover);
        if (item.type === "folder") {
          const pages = await cacheOfflineChapterPages(item.rel_path);
          pages.forEach(page => paths.add(page));
        } else if (item.rel_path) {
          paths.add(item.rel_path);
        }
      }
      const allPaths = [...paths];
      let completed = 0;
      for (let index = 0; index < allPaths.length; index += 3) {
        const batch = await Promise.allSettled(allPaths.slice(index, index + 3).map(cacheOfflineFile));
        const failed = batch.find(result => result.status === "rejected");
        if (failed) throw failed.reason;
        completed += batch.filter(result => result.status === "fulfilled" && result.value).length;
      }
      return completed;
    }

    async function removeTemporaryServerWork(title) {
      const response = await fetch(`/api/library?path=${encodeURIComponent(title)}`, { method: "DELETE" });
      if (!response.ok && response.status !== 404) {
        const data = await response.json().catch(() => ({}));
        throw new Error(data.detail || `Não foi possível remover a cópia temporária (HTTP ${response.status}).`);
      }
    }

    async function removeOfflineLibraryCache(path) {
      const normalizedPath = String(path || "").replace(/\\/g, "/").replace(/^\/+|\/+$/g, "");
      if (!normalizedPath) throw new Error("O caminho do arquivo offline é inválido.");
      const isWithinPath = candidate => candidate === normalizedPath || candidate.startsWith(`${normalizedPath}/`);
      let updatedLibrary = await getOfflineLibrarySnapshot() || [];
      const removedWork = updatedLibrary.find(obra => obra.manga === normalizedPath);
      updatedLibrary = updatedLibrary.flatMap(obra => {
        if (obra.manga === normalizedPath) return [];
        const items = (obra.items || []).filter(item => !isWithinPath(item.rel_path));
        if (!items.length) return [];
        const cover = isWithinPath(obra.cover) ? (items.find(item => item.cover)?.cover || null) : obra.cover;
        return [{ ...obra, cover, items }];
      });

      const fileCache = await caches.open(OFFLINE_FILE_CACHE_NAME);
      const fileKeys = await fileCache.keys();
      for (const request of fileKeys) {
        const cachedPath = new URL(request.url).searchParams.get("path");
        if (cachedPath && isWithinPath(cachedPath.replace(/\\/g, "/"))) await fileCache.delete(request);
      }

      const apiCache = await caches.open(OFFLINE_API_CACHE_NAME);
      const apiKeys = await apiCache.keys();
      for (const request of apiKeys) {
        const url = new URL(request.url);
        if (url.pathname.endsWith("/api/library")) {
          await apiCache.delete(request);
        } else if (url.pathname.endsWith("/api/offline-chapter-pages")) {
          const cachedPath = url.searchParams.get("path");
          if (cachedPath && isWithinPath(cachedPath.replace(/\\/g, "/"))) await apiCache.delete(request);
        }
      }

      await saveOfflineLibrarySnapshot(updatedLibrary);
      if (removedWork) {
        const record = await getOfflineWorkRecordByTitle(removedWork.manga);
        if (record?.url) await offlineDbRequest("works", "readwrite", store => store.delete(record.url));
      }
      return updatedLibrary;
    }

    function findDownloadedManga(titulo) {
      const key = normalizeMangaTitle(titulo);
      if (!key) return null;
      const exact = globalLibraryData.find(obra => normalizeMangaTitle(obra.manga) === key);
      if (exact) return exact;
      if (key.length < 5) return null;
      return globalLibraryData.find(obra => {
        const offlineKey = normalizeMangaTitle(obra.manga);
        return offlineKey.length >= 5 && (offlineKey.includes(key) || key.includes(offlineKey));
      }) || null;
    }

    async function openOfflineManga(index) {
      const obra = globalLibraryData[index];
      if (!obra) return;
      try {
        const savedWork = await getOfflineWorkRecordByTitle(obra.manga);
        if (savedWork?.manga) {
          await openManga(savedWork.url, savedWork.source, "library", obra);
          return;
        }
        if (!navigator.onLine) {
          showToast("Os detalhes desta obra não foram salvos neste dispositivo. Conecte-se e abra a obra uma vez para prepará-la para uso offline.");
          openLibraryModal(index);
          return;
        }
        const match = await findOnlineMangaMatch(obra.manga);
        if (!match) {
          showToast("Não encontrei a obra online; mostrando os arquivos offline.");
          openLibraryModal(index);
          return;
        }
        await openManga(match.url, match.fonte, "home", obra);
      } catch (err) {
        showToast(err.message);
      }
    }

    async function prepareOfflineLibrary() {
      if (!navigator.onLine) {
        showToast("Conecte-se à internet para preparar os downloads neste dispositivo.");
        return;
      }
      const library = await loadHomeLibrary();
      if (!library.length) {
        showToast("Não há downloads na Biblioteca para preparar.");
        return;
      }
      if (!await confirmAction(`Os ${library.length} mangá(s) baixados serão copiados para o armazenamento deste navegador. Isso pode ocupar bastante espaço. Deseja continuar?`, {
        title: "Preparar Biblioteca offline",
        confirmLabel: "Preparar"
      })) return;

      const buttons = [...document.querySelectorAll(".prepare-offline-btn")];
      buttons.forEach(button => { button.disabled = true; });
      let cachedFiles = 0;
      const failures = [];
      try {
        if (navigator.storage?.persist) await navigator.storage.persist();
        for (let index = 0; index < library.length; index++) {
          const obra = library[index];
          buttons.forEach(button => { button.textContent = `Preparando ${index + 1}/${library.length}...`; });
          try {
            await ensureOfflineWorkDetails(obra.manga);
            cachedFiles += await cacheOfflineLibraryWork(obra);
          } catch (error) {
            failures.push(`${obra.manga}: ${error.message}`);
          }
        }
        const snapshot = await getOfflineLibrarySnapshot();
        if (snapshot) {
          globalLibraryData = snapshot;
          renderOfflineGrid("home-library-grid", "h");
          renderLibraryGrid();
        }
        if (failures.length) {
          console.error("Alguns downloads não puderam ser preparados para uso offline.", failures);
          showToast(`Preparação parcial: ${cachedFiles} arquivo(s) salvos. Falhas: ${failures.slice(0, 2).join("; ")}`);
        } else {
          showToast(`Biblioteca preparada: ${cachedFiles} arquivo(s) salvos neste dispositivo.`);
        }
      } catch (error) {
        showToast(`Não foi possível preparar a Biblioteca: ${error.message}`);
      } finally {
        buttons.forEach(button => {
          button.disabled = false;
          button.textContent = "Preparar para offline";
        });
      }
    }

    function createShelfId() {
      if (window.crypto && typeof window.crypto.randomUUID === "function") return window.crypto.randomUUID();
      return "xxxxxxxx-xxxx-4xxx-yxxx-xxxxxxxxxxxx".replace(/[xy]/g, char => {
        const random = Math.random() * 16 | 0;
        return (char === "x" ? random : (random & 3 | 8)).toString(16);
      });
    }

    function normalizeShelfId(value) {
      const id = String(value == null ? "" : value);
      if (!/^[A-Za-z0-9_-]{1,80}$/.test(id)) throw new Error("Os dados locais da Estante contêm um identificador inválido.");
      return id;
    }

    function normalizeShelfItem(input) {
      if (!input || typeof input !== "object") throw new Error("Os dados locais da Estante contêm uma obra inválida.");
      const mediaType = String(input.media_type || "").trim().toLowerCase();
      const title = String(input.title || "").trim();
      const url = String(input.url || "").trim();
      const source = String(input.source || "").trim();
      const cover = String(input.cover || "").trim();
      const genres = Array.isArray(input.genres)
        ? [...new Set(input.genres.filter(genre => typeof genre === "string").map(genre => genre.trim()).filter(Boolean))].slice(0, 30)
        : [];
      if (!["manga", "anime"].includes(mediaType)) throw new Error("Tipo de obra inválido na Estante.");
      if (!title || title.length > 160) throw new Error("O título da obra deve ter entre 1 e 160 caracteres.");
      const validHttpUrl = value => {
        try {
          const parsed = new URL(value);
          return ["http:", "https:"].includes(parsed.protocol) && Boolean(parsed.hostname);
        } catch (_) {
          return false;
        }
      };
      if (url.length > 2048 || !validHttpUrl(url)) throw new Error("A obra precisa ter um link HTTP ou HTTPS válido.");
      if (cover && (cover.length > 2048 || !validHttpUrl(cover))) throw new Error("A capa precisa ter um link HTTP ou HTTPS válido.");
      if (mediaType === "manga" && !["GoMangas", "MangaLivre"].includes(source)) throw new Error("Fonte de mangá inválida.");
      return {
        id: input.id == null ? "" : normalizeShelfId(input.id),
        media_type: mediaType,
        title,
        url,
        source: source || "Manual",
        cover,
        genres,
        favorite: Boolean(input.favorite),
        collection_ids: Array.isArray(input.collection_ids) ? input.collection_ids.map(normalizeShelfId) : []
      };
    }

    function readShelfData() {
      let raw;
      try {
        raw = localStorage.getItem(SHELF_STORAGE_KEY);
      } catch (_) {
        throw new Error("Não foi possível ler a Estante armazenada neste navegador.");
      }
      if (!raw) return { items: [], collections: [] };

      let saved;
      try {
        saved = JSON.parse(raw);
      } catch (_) {
        throw new Error("Os dados locais da Estante estão inválidos; eles foram preservados para evitar perda.");
      }
      if (!saved || !Array.isArray(saved.items) || !Array.isArray(saved.collections)) {
        throw new Error("O formato dos dados locais da Estante é inválido.");
      }
      const collections = saved.collections.map(collection => {
        if (!collection || typeof collection.name !== "string" || !collection.name.trim() || collection.name.length > 60) {
          throw new Error("Os dados locais da Estante contêm uma coleção inválida.");
        }
        return { id: normalizeShelfId(collection.id), name: collection.name.trim() };
      });
      const collectionIds = new Set(collections.map(collection => collection.id));
      const items = saved.items.map(rawItem => {
        const item = normalizeShelfItem(rawItem);
        if (!item.id) throw new Error("Os dados locais da Estante contêm uma obra sem identificador.");
        item.collection_ids = item.collection_ids.filter(id => collectionIds.has(id));
        return item;
      });
      return { items, collections };
    }

    function normalizeBackupText(value, label, maxLength) {
      if (typeof value !== "string") throw new Error(`${label} inválido no backup.`);
      const clean = value.trim();
      if (!clean || clean.length > maxLength) throw new Error(`${label} inválido no backup.`);
      return clean;
    }

    function normalizeBackupMangaUrl(value, source, label) {
      if (typeof value !== "string" || value.length > 2048) throw new Error(`${label} inválido no backup.`);
      let parsed;
      try {
        parsed = new URL(value);
      } catch (_) {
        throw new Error(`${label} inválido no backup.`);
      }
      const domain = source === "GoMangas" ? "gomangas.com" : source === "MangaLivre" ? "mangalivre.to" : "";
      const hostname = parsed.hostname.toLowerCase();
      if (parsed.protocol !== "https:" || !domain || !(hostname === domain || hostname.endsWith(`.${domain}`))) {
        throw new Error(`${label} precisa ser um link HTTPS válido da fonte original.`);
      }
      return parsed.href.replace(/'/g, "%27");
    }

    function normalizeBackupImageUrl(value, label) {
      if (value == null || value === "") return "";
      if (typeof value !== "string" || value.length > 2048) throw new Error(`${label} inválido no backup.`);
      let parsed;
      try {
        parsed = new URL(value);
      } catch (_) {
        throw new Error(`${label} inválido no backup.`);
      }
      const hostname = parsed.hostname.toLowerCase();
      const privateIpv4 = /^(?:127|10|192\.168|169\.254)\./.test(hostname) || /^172\.(?:1[6-9]|2\d|3[01])\./.test(hostname);
      if (!["http:", "https:"].includes(parsed.protocol) || !hostname || parsed.username || parsed.password ||
          hostname === "localhost" || hostname.endsWith(".localhost") ||
          ["::1", "[::1]", "0.0.0.0"].includes(hostname) || privateIpv4) {
        throw new Error(`${label} precisa ser uma imagem HTTP ou HTTPS pública.`);
      }
      return parsed.href;
    }

    function normalizeBackupShelf(input) {
      if (!input || !Array.isArray(input.items) || !Array.isArray(input.collections) ||
          input.items.length > 2000 || input.collections.length > 200) {
        throw new Error("A Estante do backup está em formato inválido ou excede os limites.");
      }
      const collections = input.collections.map(collection => {
        if (!collection || typeof collection.name !== "string" || !collection.name.trim() || collection.name.length > 60) {
          throw new Error("O backup contém uma coleção inválida.");
        }
        const id = normalizeShelfId(collection.id);
        if (id === FAVORITES_COLLECTION_ID) throw new Error("O backup contém um identificador reservado.");
        return { id, name: collection.name.trim() };
      });
      const collectionIds = new Set();
      const collectionNames = new Set();
      collections.forEach(collection => {
        const name = collection.name.toLocaleLowerCase();
        if (collectionIds.has(collection.id) || collectionNames.has(name)) throw new Error("O backup contém coleções duplicadas.");
        collectionIds.add(collection.id);
        collectionNames.add(name);
      });
      const itemIds = new Set();
      const items = input.items.map(rawItem => {
        const item = normalizeShelfItem(rawItem);
        if (!item.id || itemIds.has(item.id)) throw new Error("O backup contém obras sem identificador ou duplicadas.");
        itemIds.add(item.id);
        if (item.media_type === "manga") item.url = normalizeBackupMangaUrl(item.url, item.source, "Link da obra");
        item.cover = normalizeBackupImageUrl(item.cover, "Capa");
        item.collection_ids = [...new Set(item.collection_ids.filter(id => collectionIds.has(id)))];
        return item;
      });
      return { items, collections };
    }

    function normalizeBackupRecentHistory(input) {
      if (!Array.isArray(input) || input.length > 24) throw new Error("O histórico do backup está em formato inválido ou excede 24 itens.");
      return input.map(item => {
        if (!item || typeof item !== "object" || Array.isArray(item)) throw new Error("O backup contém um registro de histórico inválido.");
        const fonte = item.fonte;
        const titulo = normalizeBackupText(item.titulo, "Título do histórico", 180);
        const url = normalizeBackupMangaUrl(item.url, fonte, "Link do histórico");
        const ts = item.ts == null ? 0 : Number(item.ts);
        if (!Number.isFinite(ts) || ts < 0) throw new Error("A data do histórico é inválida.");
        return {
          titulo,
          url,
          fonte,
          capa: normalizeBackupImageUrl(item.capa, "Capa do histórico"),
          generos: Array.isArray(item.generos)
            ? [...new Set(item.generos.filter(genre => typeof genre === "string").map(genre => genre.trim()).filter(Boolean))].slice(0, 20)
            : [],
          nota: item.nota == null ? "" : String(item.nota).slice(0, 40),
          ultimo_capitulo: item.ultimo_capitulo == null ? "" : String(item.ultimo_capitulo).slice(0, 120),
          ts
        };
      });
    }

    function normalizeBackupReadingProgress(input) {
      if (!Array.isArray(input) || input.length > 30) throw new Error("O progresso do backup está em formato inválido ou excede 30 itens.");
      return input.map(item => {
        if (!item || typeof item !== "object" || Array.isArray(item)) throw new Error("O backup contém um progresso de leitura inválido.");
        const fonte = item.fonte;
        const titulo = normalizeBackupText(item.titulo, "Título do progresso", 180);
        const mangaUrl = normalizeBackupMangaUrl(item.mangaUrl, fonte, "Link do mangá");
        const chapterName = normalizeBackupText(item.chapterName, "Nome do capítulo", 180);
        const chapterUrl = normalizeBackupMangaUrl(item.chapterUrl, fonte, "Link do capítulo");
        const pageIndex = Number(item.pageIndex);
        const totalPages = Number(item.totalPages);
        const ts = item.ts == null ? 0 : Number(item.ts);
        if (!Number.isInteger(pageIndex) || pageIndex < 0 || pageIndex > 100000 ||
            !Number.isInteger(totalPages) || totalPages < 0 || totalPages > 100000 ||
            (totalPages > 0 && pageIndex >= totalPages) || !Number.isFinite(ts) || ts < 0) {
          throw new Error("A posição de leitura do backup é inválida.");
        }
        return {
          titulo,
          mangaUrl,
          fonte,
          capa: normalizeBackupImageUrl(item.capa, "Capa do progresso"),
          generos: Array.isArray(item.generos)
            ? [...new Set(item.generos.filter(genre => typeof genre === "string").map(genre => genre.trim()).filter(Boolean))].slice(0, 20)
            : [],
          chapterName,
          chapterUrl,
          pageIndex,
          totalPages,
          ts
        };
      });
    }

    function readBackupArray(key, label, normalize) {
      let raw;
      try {
        raw = localStorage.getItem(key);
      } catch (_) {
        throw new Error(`Não foi possível ler ${label} deste navegador.`);
      }
      let parsed = [];
      if (raw) {
        try {
          parsed = JSON.parse(raw);
        } catch (_) {
          throw new Error(`${label} está inválido; exporte uma cópia antes de continuar.`);
        }
      }
      return normalize(parsed);
    }

    function requireProBackupAccess() {
      if (isAccessValidated()) return true;
      openAccessModal(true);
      showToast("Backup disponível apenas para usuários Pró validados.");
      return false;
    }

    function exportLocalBackup() {
      if (!requireProBackupAccess()) return;
      try {
        const backup = {
          format: BACKUP_FORMAT,
          version: BACKUP_VERSION,
          exportedAt: new Date().toISOString(),
          data: {
            shelf: readShelfData(),
            recentHistory: readBackupArray("manga_recent_history", "o histórico recente", normalizeBackupRecentHistory),
            recentChapters: readBackupArray("manga_recent_chapters", "o progresso de leitura", normalizeBackupReadingProgress)
          }
        };
        const blob = new Blob([JSON.stringify(backup, null, 2)], { type: "application/json;charset=utf-8" });
        const downloadUrl = URL.createObjectURL(blob);
        const link = document.createElement("a");
        link.href = downloadUrl;
        link.download = `syndra-backup-${new Date().toISOString().slice(0, 10)}.json`;
        document.body.appendChild(link);
        link.click();
        link.remove();
        setTimeout(() => URL.revokeObjectURL(downloadUrl), 1000);
        showToast("Backup JSON exportado.");
      } catch (error) {
        showToast(error.message || "Não foi possível exportar o backup.");
      }
    }

    function normalizeBackupFile(input) {
      if (!input || input.format !== BACKUP_FORMAT || input.version !== BACKUP_VERSION ||
          !input.data || typeof input.data !== "object") {
        throw new Error("Este arquivo não é um backup Syndra compatível.");
      }
      return {
        shelf: normalizeBackupShelf(input.data.shelf),
        recentHistory: normalizeBackupRecentHistory(input.data.recentHistory),
        recentChapters: normalizeBackupReadingProgress(input.data.recentChapters)
      };
    }

    function writeBackupAtomically(backup) {
      const updates = [
        [SHELF_STORAGE_KEY, JSON.stringify({ version: BACKUP_VERSION, ...backup.shelf })],
        ["manga_recent_history", JSON.stringify(backup.recentHistory)],
        ["manga_recent_chapters", JSON.stringify(backup.recentChapters)]
      ];
      const previous = updates.map(([key]) => [key, localStorage.getItem(key)]);
      try {
        updates.forEach(([key, value]) => localStorage.setItem(key, value));
      } catch (_) {
        let restoreFailed = false;
        previous.forEach(([key, value]) => {
          try {
            if (value == null) localStorage.removeItem(key);
            else localStorage.setItem(key, value);
          } catch (_) {
            restoreFailed = true;
          }
        });
        if (restoreFailed) throw new Error("A importação falhou e não foi possível restaurar todos os dados anteriores.");
        throw new Error("Não foi possível gravar o backup; os dados anteriores foram restaurados.");
      }
    }

    async function importLocalBackup(event) {
      if (!requireProBackupAccess()) {
        event.currentTarget.value = "";
        return;
      }
      const input = event.currentTarget;
      const file = input.files && input.files[0];
      if (!file) return;
      try {
        if (file.size > 5 * 1024 * 1024) throw new Error("O arquivo de backup excede o limite de 5 MB.");
        let parsed;
        try {
          parsed = JSON.parse(await file.text());
        } catch (_) {
          throw new Error("Não foi possível ler o JSON do backup.");
        }
        const backup = normalizeBackupFile(parsed);
        const accepted = await confirmAction(
          "A importação substituirá a Estante, os últimos lidos e o progresso deste navegador. Tokens, cota diária e preferências não serão alterados.",
          { title: "Importar backup", confirmLabel: "Importar", danger: true }
        );
        if (!accepted) return;
        writeBackupAtomically(backup);
        activeShelfCollectionId = "";
        shelfFilter = "all";
        await loadShelf();
        loadHomeHistory();
        loadRecentChapterHistory();
        showToast("Backup importado neste navegador.");
      } catch (error) {
        showToast(error.message || "Não foi possível importar o backup.");
      } finally {
        input.value = "";
      }
    }

    function cloneShelfData() {
      return {
        items: shelfData.items.map(item => ({ ...item, collection_ids: [...(item.collection_ids || [])] })),
        collections: shelfData.collections.map(collection => ({ ...collection }))
      };
    }

    function commitShelfData(next) {
      try {
        localStorage.setItem(SHELF_STORAGE_KEY, JSON.stringify({ version: 1, ...next }));
      } catch (error) {
        if (error && (error.name === "QuotaExceededError" || error.name === "NS_ERROR_DOM_QUOTA_REACHED")) {
          throw new Error("O armazenamento do navegador está cheio; libere espaço para salvar a Estante.");
        }
        throw new Error("Não foi possível salvar a Estante neste navegador.");
      }
      shelfData = next;
      renderShelf();
      updateMangaShelfButtons();
      updateAnimeShelfButtons();
    }

    function findLocalShelfItem(items, itemId) {
      return items.find(item => String(item.id) === String(itemId));
    }

    function storeShelfItem(input) {
      const item = normalizeShelfItem(input);
      const next = cloneShelfData();
      let saved = next.items.find(entry => entry.media_type === item.media_type && entry.url === item.url);
      if (saved) {
        saved.title = item.title;
        saved.source = item.source;
        saved.cover = item.cover;
        if (item.genres.length) saved.genres = item.genres;
        saved.favorite = saved.favorite || item.favorite;
      } else {
        saved = { ...item, id: createShelfId(), collection_ids: [] };
        next.items.push(saved);
      }
      commitShelfData(next);
      return saved;
    }

    function setLocalShelfFavorite(itemId, favorite) {
      const next = cloneShelfData();
      const item = findLocalShelfItem(next.items, itemId);
      if (!item) throw new Error("Obra não encontrada na Estante.");
      item.favorite = Boolean(favorite);
      if (!item.favorite && !item.collection_ids.length) {
        next.items = next.items.filter(entry => String(entry.id) !== String(itemId));
      }
      commitShelfData(next);
    }

    function addLocalShelfItemToCollection(itemId, collectionId) {
      if (collectionId === FAVORITES_COLLECTION_ID) {
        setLocalShelfFavorite(itemId, true);
        return;
      }
      const next = cloneShelfData();
      const item = findLocalShelfItem(next.items, itemId);
      const collection = next.collections.find(entry => entry.id === collectionId);
      if (!item || !collection) throw new Error("Coleção ou obra não encontrada.");
      if (!item.collection_ids.includes(collectionId)) item.collection_ids.push(collectionId);
      commitShelfData(next);
    }

    function removeLocalShelfItemFromCollection(itemId, collectionId) {
      if (collectionId === FAVORITES_COLLECTION_ID) {
        setLocalShelfFavorite(itemId, false);
        return;
      }
      const next = cloneShelfData();
      const item = findLocalShelfItem(next.items, itemId);
      if (!item || !next.collections.some(entry => entry.id === collectionId) || !item.collection_ids.includes(collectionId)) {
        throw new Error("Obra não encontrada nessa coleção.");
      }
      item.collection_ids = item.collection_ids.filter(id => id !== collectionId);
      if (!item.favorite && !item.collection_ids.length) {
        next.items = next.items.filter(entry => String(entry.id) !== String(itemId));
      }
      commitShelfData(next);
    }

    function createLocalShelfCollection(name) {
      const cleanName = String(name || "").trim();
      if (!cleanName || cleanName.length > 60) throw new Error("O nome da coleção deve ter entre 1 e 60 caracteres.");
      if (cleanName.toLocaleLowerCase() === "favoritos") throw new Error("Favoritos já é uma coleção fixa da Estante.");
      if (shelfData.collections.some(collection => collection.name.toLocaleLowerCase() === cleanName.toLocaleLowerCase())) {
        throw new Error("Já existe uma coleção com esse nome.");
      }
      const next = cloneShelfData();
      const collection = { id: createShelfId(), name: cleanName };
      next.collections.push(collection);
      commitShelfData(next);
      return collection;
    }

    function deleteLocalShelfCollection(collectionId) {
      const next = cloneShelfData();
      if (!next.collections.some(collection => collection.id === collectionId)) throw new Error("Coleção não encontrada.");
      next.collections = next.collections.filter(collection => collection.id !== collectionId);
      next.items.forEach(item => {
        item.collection_ids = item.collection_ids.filter(id => id !== collectionId);
      });
      next.items = next.items.filter(item => item.favorite || item.collection_ids.length);
      commitShelfData(next);
    }

    async function refreshShelfData() {
      shelfData = readShelfData();
      renderShelf();
      updateMangaShelfButtons();
      return shelfData;
    }

    window.addEventListener("storage", event => {
      if (event.key !== SHELF_STORAGE_KEY) return;
      try {
        shelfData = readShelfData();
        renderShelf();
        updateMangaShelfButtons();
      } catch (err) {
        showToast(err.message);
      }
    });

    function loadShelf() {
      const gate = document.getElementById("shelf-gate");
      const content = document.getElementById("shelf-content");
      const validated = isAccessValidated();
      if (!validated) {
        shelfData = { items: [], collections: [] };
        activeShelfCollectionId = "";
        renderShelf();
        content.classList.add("hidden");
        gate.classList.remove("hidden");
        document.getElementById("shelf-gate-message").textContent = "A Estante com favoritos e coleções está disponível para usuários validados.";
        const gateButton = document.getElementById("shelf-gate-button");
        gateButton.textContent = "Validar token";
        gateButton.onclick = () => openAccessModal();
        return Promise.resolve(null);
      }
      gate.classList.add("hidden");
      content.classList.remove("hidden");
      document.getElementById("shelf-items-grid").innerHTML = `<div class="empty-state" style="grid-column:1/-1;">Carregando sua Estante...</div>`;
      return refreshShelfData().catch(err => {
        document.getElementById("shelf-items-grid").innerHTML = `<div class="empty-state" style="grid-column:1/-1;">${esc(err.message)}</div>`;
        showToast(err.message);
        return null;
      });
    }

    function renderShelf() {
      const collectionsGrid = document.getElementById("shelf-collections-grid");
      const itemsGrid = document.getElementById("shelf-items-grid");
      if (!collectionsGrid || !itemsGrid) return;
      if (activeShelfCollectionId && activeShelfCollectionId !== FAVORITES_COLLECTION_ID &&
          !shelfData.collections.some(item => item.id === activeShelfCollectionId)) {
        activeShelfCollectionId = "";
      }
      const collections = [
        {
          id: FAVORITES_COLLECTION_ID,
          name: "Favoritos",
          item_count: shelfData.items.filter(item => item.favorite).length,
          fixed: true
        },
        ...shelfData.collections.map(collection => ({
          ...collection,
          item_count: shelfData.items.filter(item => (item.collection_ids || []).includes(collection.id)).length
        }))
      ];
      collectionsGrid.innerHTML = collections.map(collection => `
            <div class="shelf-collection-card ${activeShelfCollectionId === collection.id ? "active" : ""}">
              <div class="shelf-collection-info">
                <button class="shelf-collection-name" type="button" onclick="toggleShelfCollection('${esc(collection.id)}')">${esc(collection.name)}</button>
                <span class="card-meta">${collection.item_count} obra(s)</span>
              </div>
              <div class="shelf-collection-actions">
                <button class="btn btn-secondary btn-sm" type="button" onclick="toggleShelfCollection('${esc(collection.id)}')">${activeShelfCollectionId === collection.id ? "Fechar" : "Ver"}</button>
                ${collection.fixed ? "" : `<button class="btn btn-danger btn-sm" type="button" onclick="deleteShelfCollection('${esc(collection.id)}')">Apagar</button>`}
              </div>
            </div>
          `).join("");

      document.querySelectorAll("[data-shelf-filter]").forEach(button => {
        button.classList.toggle("active", button.dataset.shelfFilter === shelfFilter);
      });
      const selectedCollection = activeShelfCollectionId === FAVORITES_COLLECTION_ID
        ? { name: "Favoritos" }
        : shelfData.collections.find(item => item.id === activeShelfCollectionId);
      document.getElementById("shelf-items-title").textContent = selectedCollection
        ? `Coleção: ${selectedCollection.name}`
        : shelfFilter === "favorites" ? "Meus favoritos"
        : shelfFilter === "manga-favorites" ? "Mangás favoritos"
        : shelfFilter === "anime-favorites" ? "Animes favoritos"
        : "Obras salvas";
      const visibleItems = shelfData.items.filter(item => {
        if (activeShelfCollectionId === FAVORITES_COLLECTION_ID && !item.favorite) return false;
        if (activeShelfCollectionId && activeShelfCollectionId !== FAVORITES_COLLECTION_ID &&
            !(item.collection_ids || []).includes(activeShelfCollectionId)) return false;
        if (shelfFilter === "favorites" && !item.favorite) return false;
        if (shelfFilter === "manga-favorites" && (item.media_type !== "manga" || !item.favorite)) return false;
        if (shelfFilter === "anime-favorites" && (item.media_type !== "anime" || !item.favorite)) return false;
        return true;
      });
      if (!visibleItems.length) {
        itemsGrid.innerHTML = `<div class="empty-state" style="grid-column:1/-1;">${activeShelfCollectionId ? "Esta coleção ainda não tem obras." : shelfFilter === "favorites" || shelfFilter === "manga-favorites" || shelfFilter === "anime-favorites" ? "Nenhum favorito nesta seção ainda." : "Nenhuma obra salva. Favorite um mangá ou adicione um anime."}</div>`;
        return;
      }
      itemsGrid.innerHTML = visibleItems.map(item => {
        const coverRef = item.media_type === "manga"
          ? item.source === "GoMangas" ? "https://gomangas.com/" : "https://mangalivre.to/"
          : item.url;
        const cover = item.cover ? proxyUrl(item.cover, coverRef) : "";
        const removeLabel = activeShelfCollectionId === FAVORITES_COLLECTION_ID
          ? "Remover dos favoritos"
          : "Tirar da coleção";
        const removeFromCollection = activeShelfCollectionId
          ? `<button class="btn btn-secondary btn-sm" type="button" onclick="event.stopPropagation();removeShelfItemFromCollection('${esc(item.id)}')">${removeLabel}</button>`
          : "";
        return `
          <div class="card" onclick="openShelfItem('${esc(item.id)}')">
            <div class="card-thumb">
              ${cover ? `<img src="${cover}" alt="${esc(item.title)}" loading="lazy" onerror="this.parentElement.innerHTML='<div class=card-no-img>Sem capa</div>'" />` : `<div class="card-no-img">Sem capa</div>`}
              <span class="shelf-item-type">${item.media_type === "manga" ? "Mangá" : "Anime"}</span>
              ${item.favorite ? `<span class="rating-tag">${ico("star")} Favorito</span>` : ""}
            </div>
            <div class="card-body">
              <div class="card-title">${esc(item.title)}</div>
              <div class="card-meta">${item.media_type === "manga" ? "Mangá" : "Anime adicionado manualmente"}</div>
              <div class="shelf-item-actions">
                <button class="btn ${item.favorite ? "btn-accent" : "btn-secondary"} btn-sm" type="button" onclick="event.stopPropagation();toggleShelfFavorite('${esc(item.id)}')">${item.favorite ? "Remover favorito" : "Favoritar"}</button>
                <button class="btn btn-secondary btn-sm" type="button" onclick="event.stopPropagation();openShelfCollectionPicker('${esc(item.id)}')">Coleção</button>
                ${removeFromCollection}
              </div>
            </div>
          </div>
        `;
      }).join("");
    }

    function setShelfFilter(filter) {
      shelfFilter = filter;
      renderShelf();
    }

    function toggleShelfCollection(collectionId) {
      activeShelfCollectionId = activeShelfCollectionId === collectionId ? "" : collectionId;
      shelfFilter = "all";
      renderShelf();
    }

    async function openShelfItem(itemId) {
      const item = findLocalShelfItem(shelfData.items, itemId);
      if (!item) return;
      if (item.media_type === "manga") openManga(item.url, item.source, "library");
      else {
        let animeId = 0;
        try {
          const savedUrl = new URL(item.url);
          const path = savedUrl.pathname.split("/").filter(Boolean);
          if (["anilist.co", "www.anilist.co"].includes(savedUrl.hostname.toLowerCase()) && path[0] === "anime") {
            animeId = Number(path[1]);
          }
        } catch (_) {}
        if (!Number.isSafeInteger(animeId) || animeId < 1) {
          window.open(item.url, "_blank", "noopener,noreferrer");
          return;
        }

        let anime = animeCatalogItems.find(entry => Number(entry.id) === animeId) || homeAnimeById[animeId];
        if (!anime) {
          const recent = getHistory().find(entry => entry.kind === "anime" && Number(entry.id) === animeId);
          anime = recent?.anime;
        }
        try {
          if (!anime) {
            const response = await fetch(`/api/anime-catalog?anilist_id=${animeId}`);
            const data = await response.json();
            if (!response.ok) throw new Error(data.detail || "Não foi possível carregar os detalhes deste anime.");
            anime = Array.isArray(data.items) ? data.items.find(entry => Number(entry.id) === animeId) : null;
          }
          if (!anime) throw new Error("Este anime não foi encontrado no catálogo.");
          if (currentCatalogAnime) closeAnimeDetails();
          openAnimeTab();
          openAnimeDetails(anime);
        } catch (error) {
          showToast(error.message || "Não foi possível abrir os detalhes deste anime.");
        }
      }
    }

    function findShelfManga(manga) {
      return shelfData.items.find(item => item.media_type === "manga" && item.url === manga.url);
    }

    function updateMangaShelfButtons() {
      const button = document.getElementById("manga-favorite-btn");
      if (!button || !currentManga) return;
      const item = findShelfManga(currentManga);
      const validated = isAccessValidated();
      button.innerHTML = `${ico("star")} ${item && item.favorite ? "Remover dos favoritos" : validated ? "Favoritar" : "Favoritos Pró"}`;
      button.classList.toggle("btn-accent", Boolean(item && item.favorite));
      button.classList.toggle("btn-secondary", !item || !item.favorite);
    }

    function animeShelfItemData(anime, favorite) {
      const animeId = Number(anime && anime.id);
      if (!Number.isSafeInteger(animeId) || animeId < 1) {
        throw new Error("Não foi possível identificar este anime para salvá-lo.");
      }
      return {
        media_type: "anime",
        title: anime.title,
        url: `https://anilist.co/anime/${animeId}`,
        source: "AniList",
        cover: anime.cover || anime.banner || "",
        genres: Array.isArray(anime.genres) ? anime.genres : [],
        favorite: Boolean(favorite)
      };
    }

    function findShelfAnime(anime) {
      if (!anime) return null;
      const animeId = Number(anime.id);
      if (!Number.isSafeInteger(animeId) || animeId < 1) return null;
      return shelfData.items.find(item => {
        if (item.media_type !== "anime") return false;
        const savedUrl = new URL(item.url);
        const path = savedUrl.pathname.split("/").filter(Boolean);
        return ["anilist.co", "www.anilist.co"].includes(savedUrl.hostname.toLowerCase()) &&
          path[0] === "anime" && Number(path[1]) === animeId;
      });
    }

    function updateAnimeShelfButtons() {
      const button = document.getElementById("anime-favorite-btn");
      if (!button || !currentCatalogAnime) return;
      const item = findShelfAnime(currentCatalogAnime);
      const validated = isAccessValidated();
      button.innerHTML = `${ico("star")} ${item && item.favorite ? "Remover dos favoritos" : validated ? "Favoritar" : "Favoritos Pró"}`;
      button.classList.toggle("btn-accent", Boolean(item && item.favorite));
      button.classList.toggle("btn-secondary", !item || !item.favorite);
    }

    async function toggleCurrentAnimeFavorite() {
      if (!isAccessValidated()) { openAccessModal(); return; }
      if (!currentCatalogAnime) return;
      try {
        const item = findShelfAnime(currentCatalogAnime);
        if (item) {
          setLocalShelfFavorite(item.id, !item.favorite);
        } else {
          storeShelfItem(animeShelfItemData(currentCatalogAnime, true));
        }
        showToast(item && item.favorite ? "Removido dos favoritos." : "Adicionado aos favoritos.");
      } catch (err) {
        showToast(err.message);
      }
    }

    async function addCurrentAnimeToCollection() {
      if (!isAccessValidated()) { openAccessModal(); return; }
      if (!currentCatalogAnime) return;
      try {
        const item = findShelfAnime(currentCatalogAnime) ||
          storeShelfItem(animeShelfItemData(currentCatalogAnime, false));
        pendingShelfItemId = item.id;
        showShelfCollectionPicker(item.id);
      } catch (err) {
        showToast(err.message);
      }
    }

    async function toggleCurrentMangaFavorite() {
      if (!isAccessValidated()) { openAccessModal(); return; }
      if (!currentManga) return;
      try {
        const item = findShelfManga(currentManga);
        if (item) {
          setLocalShelfFavorite(item.id, !item.favorite);
        } else {
          storeShelfItem({
            media_type: "manga", title: currentManga.titulo, url: currentManga.url,
            source: currentManga.fonte, cover: currentManga.capa || "",
            genres: Array.isArray(currentManga.generos) ? currentManga.generos : [], favorite: true
          });
        }
        showToast(item && item.favorite ? "Removido dos favoritos." : "Adicionado aos favoritos.");
      } catch (err) {
        showToast(err.message);
      }
    }

    async function toggleShelfFavorite(itemId) {
      if (!isAccessValidated()) { openAccessModal(); return; }
      const item = findLocalShelfItem(shelfData.items, itemId);
      if (!item) return;
      try {
        setLocalShelfFavorite(itemId, !item.favorite);
        showToast(item.favorite ? "Removido dos favoritos." : "Adicionado aos favoritos.");
      } catch (err) {
        showToast(err.message);
      }
    }

    async function addCurrentMangaToCollection() {
      if (!isAccessValidated()) { openAccessModal(); return; }
      if (!currentManga) return;
      try {
        const item = storeShelfItem({
          media_type: "manga", title: currentManga.titulo, url: currentManga.url,
          source: currentManga.fonte, cover: currentManga.capa || "",
          genres: Array.isArray(currentManga.generos) ? currentManga.generos : [], favorite: false
        });
        pendingShelfItemId = item.id;
        showShelfCollectionPicker(item.id);
      } catch (err) {
        showToast(err.message);
      }
    }

    function showShelfCollectionPicker(itemId) {
      pendingShelfItemId = itemId;
      const select = document.getElementById("shelf-collection-picker-select");
      const collections = [
        { id: FAVORITES_COLLECTION_ID, name: "Favoritos" },
        ...shelfData.collections
      ];
      select.innerHTML = collections.map(collection =>
        `<option value="${esc(collection.id)}">${esc(collection.name)}</option>`
      ).join("");
      document.getElementById("shelf-collection-picker-help").textContent =
        "Escolha uma coleção para guardar esta obra. Favoritos também aparece aqui.";
      document.getElementById("shelf-collection-picker-submit").disabled = false;
      document.getElementById("shelf-collection-picker-modal").classList.remove("hidden");
    }

    async function openShelfCollectionPicker(itemId) {
      if (!isAccessValidated()) { openAccessModal(); return; }
      try {
        showShelfCollectionPicker(itemId);
      } catch (err) {
        showToast(err.message);
      }
    }

    async function addShelfItemToSelectedCollection(event) {
      event.preventDefault();
      if (pendingShelfItemId === null) return;
      const collectionId = document.getElementById("shelf-collection-picker-select").value;
      if (!collectionId) return;
      try {
        addLocalShelfItemToCollection(pendingShelfItemId, collectionId);
        closeShelfModal(null, "shelf-collection-picker-modal");
        pendingShelfItemId = null;
        showToast(collectionId === FAVORITES_COLLECTION_ID
          ? "Obra adicionada aos favoritos."
          : "Obra adicionada à coleção.");
      } catch (err) {
        showToast(err.message);
      }
    }

    async function removeShelfItemFromCollection(itemId) {
      if (!activeShelfCollectionId) return;
      try {
        const wasFavorites = activeShelfCollectionId === FAVORITES_COLLECTION_ID;
        removeLocalShelfItemFromCollection(itemId, activeShelfCollectionId);
        showToast(wasFavorites
          ? "Obra removida dos favoritos."
          : "Obra removida da coleção.");
      } catch (err) {
        showToast(err.message);
      }
    }

    function openCreateCollectionModal() {
      if (!isAccessValidated()) { openAccessModal(); return; }
      document.getElementById("shelf-collection-create-modal").classList.remove("hidden");
      document.getElementById("shelf-collection-name").focus();
    }

    function openCreateCollectionFromPicker() {
      closeShelfModal(null, "shelf-collection-picker-modal", true);
      openCreateCollectionModal();
    }

    async function createShelfCollection(event) {
      event.preventDefault();
      const input = document.getElementById("shelf-collection-name");
      try {
        createLocalShelfCollection(input.value);
        input.value = "";
        const pendingItemId = pendingShelfItemId;
        closeShelfModal(null, "shelf-collection-create-modal", true);
        showToast("Coleção criada.");
        if (pendingItemId !== null) showShelfCollectionPicker(pendingItemId);
      } catch (err) {
        showToast(err.message);
      }
    }

    async function deleteShelfCollection(collectionId) {
      const collection = shelfData.collections.find(item => item.id === collectionId);
      if (!collection || !await confirmAction(`Apagar a coleção "${collection.name}"?`, { title: "Apagar coleção", confirmLabel: "Apagar", danger: true })) return;
      try {
        deleteLocalShelfCollection(collectionId);
        if (activeShelfCollectionId === collectionId) activeShelfCollectionId = "";
        showToast("Coleção apagada.");
      } catch (err) {
        showToast(err.message);
      }
    }

    function openAnimeFavoriteModal() {
      if (!isAccessValidated()) { openAccessModal(); return; }
      document.getElementById("anime-favorite-modal").classList.remove("hidden");
      document.getElementById("anime-favorite-name").focus();
    }

    async function saveManualAnime(event) {
      event.preventDefault();
      try {
        storeShelfItem({
          media_type: "anime",
          title: document.getElementById("anime-favorite-name").value.trim(),
          url: document.getElementById("anime-favorite-url").value.trim(),
          cover: document.getElementById("anime-favorite-cover").value.trim(),
          source: "Manual",
          favorite: true
        });
        event.target.reset();
        closeShelfModal(null, "anime-favorite-modal");
        setShelfFilter("anime-favorites");
        showToast("Anime adicionado aos favoritos.");
      } catch (err) {
        showToast(err.message);
      }
    }

    function closeShelfModal(event, modalId, preservePending = false) {
      if (event && event.target !== event.currentTarget) return;
      document.getElementById(modalId).classList.add("hidden");
      if (!preservePending && (modalId === "shelf-collection-picker-modal" || modalId === "shelf-collection-create-modal")) {
        const pending = findLocalShelfItem(shelfData.items, pendingShelfItemId);
        if (pending && !pending.favorite && !pending.collection_ids.length) {
          const next = cloneShelfData();
          next.items = next.items.filter(item => String(item.id) !== String(pendingShelfItemId));
          try {
            commitShelfData(next);
          } catch (err) {
            showToast(err.message);
          }
        }
        pendingShelfItemId = null;
      }
    }

    function renderLibraryGrid() {
      const container = document.getElementById("library-grid");
      if (!container) return;
      if (!globalLibraryData.length) {
        container.innerHTML = `<div class="empty-state" style="grid-column:1/-1;">Nenhum mang\u00e1 baixado na biblioteca ainda.</div>`;
        return;
      }
      container.innerHTML = globalLibraryData.map((obra, idx) => {
        const tid = `lib-thumb-${idx}`;
        const coverUrl = obra.cover ? localApiUrl(`/api/file?path=${encodeURIComponent(obra.cover)}`) : getCachedCover(obra.manga);
        if (!coverUrl) setTimeout(() => resolveOfflineCover(obra.manga, tid), 50);
        return `<div class="card" onclick="openOfflineManga(${idx})"><div class="card-thumb" id="${tid}">${coverUrl ? `<img src="${coverUrl}" alt="${esc(obra.manga)}" loading="lazy" />` : `<div class="card-no-img">Buscando capa...</div>`}<span class="source-tag source-offline">Offline</span></div><div class="card-body"><div class="card-title">${esc(obra.manga)} <span style="font-size:0.82em;color:var(--muted);font-weight:500;">(Offline)</span></div><div class="card-meta">${obra.items.length} cap\u00edtulo(s)</div><button class="btn btn-danger btn-sm" type="button" data-delete-offline-path="${esc(obra.manga)}" data-delete-offline-label="${esc(obra.manga)}" onclick="event.stopPropagation();deleteOfflineFromButton(this)">Apagar download</button></div></div>`;
      }).join("");
    }

    async function refreshOfflineLibraryViews() {
      globalLibraryData = await fetchOfflineLibrary();
      renderOfflineGrid("home-library-grid", "h");
      renderLibraryGrid();
    }

    function loadLibrary() {
      loadShelf();
      loadHomeHistory();
      loadRecentChapterHistory();
      refreshOfflineLibraryViews().catch(error => {
        renderErrorPanel("library-grid", error, {
          title: "Não foi possível carregar os downloads",
          message: "Tente novamente ou volte quando a conexão estiver disponível.",
          compact: true,
          retryLabel: "Tentar novamente",
          retry: () => loadLibrary()
        });
      });
    }

    function openLibraryModal(idx) {
      const obra = globalLibraryData[idx];
      if (!obra) return;
      document.getElementById("lib-modal-title").textContent = obra.manga + " (Offline)";
      const container = document.getElementById("lib-modal-items");
      container.style.gridTemplateColumns = "repeat(auto-fill, minmax(190px, 1fr))";
      const fallbackCover = getCachedCover(obra.manga);
      container.innerHTML = obra.items.map(it => {
        const isFile = it.type !== "folder";
        const thumbUrl = it.cover ? localApiUrl(`/api/file?path=${encodeURIComponent(it.cover)}`) : fallbackCover;
        return `<div class="netflix-card"><div class="netflix-thumb" style="aspect-ratio:3/4;background:#e2e8f0;">${thumbUrl ? `<img src="${thumbUrl}" alt="${esc(it.name)}" loading="lazy" />` : `<div class="card-no-img">Sem pr\u00e9via</div>`}<span class="netflix-badge">${it.items_count ? it.items_count + ' p\u00e1gs' : esc(it.type.toUpperCase())}</span></div><div class="netflix-body" style="flex-direction:column;align-items:flex-start;gap:8px;"><strong class="netflix-title" style="width:100%;white-space:normal;display:-webkit-box;-webkit-line-clamp:2;-webkit-box-orient:vertical;height:2.6em;line-height:1.3;" title="${esc(it.name)}">${esc(it.name)}</strong><div style="display:flex;width:100%;justify-content:space-between;align-items:center;"><span style="font-size:0.78rem;color:var(--muted);">${it.size_kb} KB</span>${isFile ? `<a class="btn btn-sm btn-success" href="${apiUrl(`/api/file?path=${encodeURIComponent(it.rel_path)}`)}" target="_blank" rel="noopener" data-offline-file-path="${esc(it.rel_path)}" onclick="openOfflineFile(event, this.dataset.offlineFilePath, ${it.type !== "pdf"})">${ico("globe")} Abrir</a>` : `<span class="pill">Pasta</span>`}</div><button class="btn btn-sm btn-danger" type="button" style="width:100%;" data-delete-offline-path="${esc(it.rel_path)}" data-delete-offline-label="${esc(it.name)}" onclick="event.stopPropagation();deleteOfflineFromButton(this)">Apagar ${isFile ? "arquivo" : "pasta"}</button></div></div>`;
      }).join("");
      document.getElementById("library-modal").classList.remove("hidden");
    }

    function closeLibraryModal() {
      document.getElementById("library-modal").classList.add("hidden");
    }

    async function deleteOfflineFromButton(button) {
      const path = button?.dataset?.deleteOfflinePath;
      if (!path) {
        showToast("Não foi possível identificar o arquivo offline.");
        return;
      }
      const label = button.dataset.deleteOfflineLabel || "este item";
      if (!await confirmAction(`Excluir "${label}" dos arquivos offline? Essa ação não pode ser desfeita.`, { title: "Excluir arquivo offline", confirmLabel: "Excluir", danger: true })) return;
      button.disabled = true;
      let serverDeleted = false;
      let serverError = null;
      try {
        if (navigator.onLine) {
          try {
            const response = await fetch(`/api/library?path=${encodeURIComponent(path)}`, { method: "DELETE" });
            const result = await response.json().catch(() => ({}));
            if (response.ok || response.status === 404) serverDeleted = true;
            else serverError = new Error(result.detail || "O servidor não confirmou a exclusão.");
          } catch (error) {
            serverError = error;
          }
        }

        globalLibraryData = await removeOfflineLibraryCache(path);
        renderOfflineGrid("home-library-grid", "h");
        renderLibraryGrid();
        closeLibraryModal();
        if (serverDeleted) {
          try {
            await refreshOfflineLibraryViews();
          } catch (error) {
            console.error("A exclusão foi feita, mas a biblioteca não pôde ser atualizada do servidor.", error);
          }
          showToast("Arquivo offline excluído.");
        } else {
          if (serverError) console.error("A cópia do servidor não foi excluída.", serverError);
          showToast("Cópia offline removida deste dispositivo. A cópia no servidor permanece e poderá reaparecer quando houver conexão.");
        }
      } catch (error) {
        button.disabled = false;
        showToast(error.message || "Não foi possível excluir o arquivo offline.");
      }
    }

    function loadYouTubeIframeApi() {
      if (window.YT && window.YT.Player) return Promise.resolve(window.YT);
      if (youtubeIframeApiPromise) return youtubeIframeApiPromise;
      youtubeIframeApiPromise = new Promise((resolve, reject) => {
        let settled = false;
        let timeoutId;
        const finish = (error) => {
          if (settled) return;
          settled = true;
          clearTimeout(timeoutId);
          if (error) reject(error);
          else resolve(window.YT);
        };
        timeoutId = setTimeout(() => finish(new Error("O player do YouTube demorou para carregar.")), 15000);
        window.onYouTubeIframeAPIReady = () => {
          if (window.YT && window.YT.Player) finish();
          else finish(new Error("A API do player do YouTube não ficou disponível."));
        };
        let script = document.querySelector('script[src="https://www.youtube.com/iframe_api"]');
        if (!script) {
          script = document.createElement("script");
          script.src = "https://www.youtube.com/iframe_api";
          script.async = true;
          document.head.appendChild(script);
        }
        script.addEventListener("error", () => finish(new Error("Não foi possível carregar o player do YouTube.")), { once: true });
      }).catch((error) => {
        youtubeIframeApiPromise = null;
        throw error;
      });
      return youtubeIframeApiPromise;
    }

    function destroyAnimePlayer() {
      if (!animePlayerInstance) return;
      const player = animePlayerInstance;
      animePlayerInstance = null;
      if (typeof player.destroy === "function") player.destroy();
    }

    function isChapterReaderOpen() {
      const reader = document.getElementById("chapter-reader");
      return Boolean(reader && !reader.classList.contains("hidden"));
    }

    function advanceAnimeVideo(requestId, failedIndex, reason) {
      if (isChapterReaderOpen() || requestId !== animePlayerRequestId || failedIndex !== animePlayerIndex) return;
      const nextIndex = failedIndex + 1;
      const status = document.getElementById("anime-player-status");
      const nextButton = document.getElementById("anime-video-next");
      animePlayerIndex = nextIndex;
      destroyAnimePlayer();
      if (nextIndex >= animePlayerCandidates.length) {
        if (status) {
          status.textContent = "Todas as opções de vídeo encontradas estão indisponíveis para reprodução.";
          status.classList.remove("hidden");
        }
        if (nextButton) nextButton.classList.add("hidden");
        return;
      }

      if (status) {
        status.textContent = reason || "Trocando para a próxima opção de vídeo...";
        status.classList.remove("hidden");
      }
      if (nextButton) nextButton.classList.remove("hidden");
      const candidate = animePlayerCandidates[nextIndex];
      const externalLink = document.getElementById("anime-video-link");
      if (externalLink && animePlayerIsOpening) externalLink.href = candidate.video_url;
      startAnimeVideoCandidate(requestId);
    }

    function startAnimeVideoCandidate(requestId) {
      if (isChapterReaderOpen() || requestId !== animePlayerRequestId) return;
      const candidateIndex = animePlayerIndex;
      const candidate = animePlayerCandidates[candidateIndex];
      const container = document.getElementById("anime-player-container");
      if (!candidate || !container) return;
      container.innerHTML = '<div id="anime-player-target"></div>';
      loadYouTubeIframeApi().then((youtube) => {
        if (isChapterReaderOpen() || requestId !== animePlayerRequestId || candidateIndex !== animePlayerIndex) return;
        const target = document.getElementById("anime-player-target");
        if (!target) return;
        const player = new youtube.Player(target, {
          videoId: candidate.video_id,
          playerVars: { rel: 0, playsinline: 1, enablejsapi: 1, origin: window.location.origin },
          events: {
            onReady: (event) => {
              if (isChapterReaderOpen() || requestId !== animePlayerRequestId || candidateIndex !== animePlayerIndex) return;
              event.target.getIframe().title = candidate.video_title;
              const status = document.getElementById("anime-player-status");
              if (status) status.classList.add("hidden");
              animePlayerInstance = event.target;
            },
            onError: () => advanceAnimeVideo(
              requestId,
              candidateIndex,
              "Este vídeo está indisponível; tentando a próxima opção..."
            )
          }
        });
        if (requestId === animePlayerRequestId && candidateIndex === animePlayerIndex) {
          animePlayerInstance = player;
        } else {
          player.destroy();
        }
      }).catch(() => {
        if (isChapterReaderOpen() || requestId !== animePlayerRequestId || candidateIndex !== animePlayerIndex) return;
        container.innerHTML = `<iframe src="${esc(candidate.embed_url)}" title="${esc(candidate.video_title)}" loading="eager" referrerpolicy="origin" allow="accelerometer; autoplay; clipboard-write; encrypted-media; gyroscope; picture-in-picture; web-share" allowfullscreen></iframe>`;
        const status = document.getElementById("anime-player-status");
        if (status && animePlayerCandidates.length > 1) {
          status.textContent = "A detecção automática não carregou. Se este vídeo estiver indisponível, avance para a próxima opção.";
          status.classList.remove("hidden");
        }
      });
    }

    async function loadAnimeAdaptation(manga) {
      const requestId = ++animeAdaptationRequestId;
      animePlayerRequestId = requestId;
      destroyAnimePlayer();
      animePlayerCandidates = [];
      animePlayerIndex = 0;
      animePlayerIsOpening = false;
      const panel = document.getElementById("anime-adaptation-section");
      if (!panel) return;
      panel.classList.add("hidden");
      panel.innerHTML = "";
      try {
        const response = await fetch(`/api/anime-adaptation?title=${encodeURIComponent(manga.titulo)}`);
        let data;
        try {
          data = await response.json();
        } catch (_) {
          throw new Error("A resposta da busca de anime veio em formato inválido.");
        }
        if (!response.ok) throw new Error(data.detail || "Não foi possível consultar a adaptação em anime agora.");
        if (requestId !== animeAdaptationRequestId || currentManga?.url !== manga.url) return;
        const anime = data.anime;
        if (!anime || !anime.title) return;

        let malUrl = null;
        if (anime.url) {
          try {
            const candidate = new URL(anime.url);
            if (candidate.protocol === "https:" && candidate.hostname === "myanimelist.net") malUrl = candidate;
          } catch (_) {}
        }

        const rawCandidates = Array.isArray(anime.openings) && anime.openings.length
          ? anime.openings
          : [anime];
        const candidates = [];
        const seenVideoIds = new Set();
        for (const raw of rawCandidates) {
          if (!raw || typeof raw !== "object" || typeof raw.embed_url !== "string") continue;
          try {
            const embedUrl = new URL(raw.embed_url);
            const embedMatch = embedUrl.pathname.match(/^\/embed\/([A-Za-z0-9_-]{11})$/);
            if (embedUrl.protocol !== "https:" ||
                !["www.youtube.com", "www.youtube-nocookie.com"].includes(embedUrl.hostname) ||
                !embedMatch) continue;
            const videoId = embedMatch[1];
            if (seenVideoIds.has(videoId)) continue;
            const videoUrl = raw.video_url ? new URL(raw.video_url) : new URL(`https://www.youtube.com/watch?v=${videoId}`);
            if (videoUrl.protocol !== "https:" || videoUrl.hostname !== "www.youtube.com" ||
                videoUrl.pathname !== "/watch" || videoUrl.searchParams.get("v") !== videoId) continue;
            seenVideoIds.add(videoId);
            candidates.push({
              video_id: videoId,
              video_url: videoUrl.href,
              embed_url: embedUrl.href,
              video_title: typeof raw.video_title === "string" ? raw.video_title : anime.title
            });
          } catch (_) {}
        }
        if (!malUrl && !candidates.length) return;

        const useYoutubeLink = anime.video_source === "youtube" && candidates.length > 0;
        const externalUrl = useYoutubeLink ? new URL(candidates[0].video_url) : malUrl || new URL(candidates[0].video_url);
        const externalLabel = useYoutubeLink ? "Ver opening no YouTube" : malUrl ? "Ver no MyAnimeList" : "Ver opening no YouTube";
        const externalDescription = useYoutubeLink
          ? "Abrir a opening correspondente no YouTube"
          : malUrl ? "Abrir a página deste anime no MyAnimeList" : "Abrir a opening correspondente no YouTube";
        const sectionLabel = malUrl
          ? (anime.video_source === "youtube" ? "Opening encontrada no YouTube" : "Adaptação em anime")
          : "Opening encontrada no YouTube";
        const playerTitle = anime.video_source === "youtube"
          ? candidates[0]?.video_title || anime.title
          : `Trailer de ${anime.title}`;
        animePlayerCandidates = candidates;
        animePlayerIndex = 0;
        animePlayerIsOpening = useYoutubeLink;
        panel.innerHTML = `
          <div class="anime-adaptation-head">
            <div>
              <div class="anime-adaptation-kicker">${sectionLabel}</div>
              <h2 class="anime-adaptation-title">${esc(anime.title)}</h2>
            </div>
            <a id="anime-video-link" class="anime-mal-link" href="${esc(externalUrl.href)}" target="_blank" rel="noopener noreferrer" aria-label="${externalDescription}">
              <svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M14 3h7v7"/><path d="M10 14 21 3"/><path d="M19 13v6a2 2 0 0 1-2 2H5a2 2 0 0 1-2-2V7a2 2 0 0 1 2-2h6"/></svg>
              ${externalLabel}
            </a>
            ${useYoutubeLink && malUrl
              ? `<a class="anime-mal-link" href="${esc(malUrl.href)}" target="_blank" rel="noopener noreferrer" aria-label="Abrir a página deste anime no MyAnimeList">Ver no MyAnimeList</a>`
              : ""}
          </div>
          ${candidates.length
            ? `<div id="anime-player-container" class="anime-player"><div id="anime-player-target"></div></div>
               <button id="anime-video-next" class="btn btn-secondary anime-video-next${candidates.length > 1 ? "" : " hidden"}" type="button" onclick="advanceAnimeVideo(animePlayerRequestId, animePlayerIndex, 'Trocando para a próxima opção de vídeo...')">Próxima opening</button>
               <p id="anime-player-status" class="anime-no-trailer hidden" role="status"></p>`
            : `<p class="anime-no-trailer">Anime encontrado, mas não foi possível localizar uma opening correspondente para incorporar.</p>`}
        `;
        const readerOpen = isChapterReaderOpen();
        if (!readerOpen) panel.classList.remove("hidden");
        if (candidates.length && !readerOpen) startAnimeVideoCandidate(requestId);
      } catch (err) {
        if (requestId === animeAdaptationRequestId && currentManga?.url === manga.url) {
          const readerOpen = isChapterReaderOpen();
          if (!readerOpen) {
            panel.classList.remove("hidden");
            renderErrorPanel(panel, err, {
              title: "Não foi possível verificar o anime",
              message: "A busca da adaptação falhou. Tente novamente mais tarde.",
              compact: true,
              retryLabel: "Tentar novamente",
              retry: () => loadAnimeAdaptation(manga)
            });
          }
        }
      }
    }

    function renderDetails(manga) {
      const ref = manga.fonte === "GoMangas" ? "https://gomangas.com/" : manga.url;
      const capaProxied = manga.capa ? proxyUrl(manga.capa, ref) : "";
      const bannerProxied = manga.banner ? proxyUrl(manga.banner, ref) : capaProxied;
      const capaDown = manga.capa ? proxyUrl(manga.capa, ref, true, `${manga.titulo}_capa`) : "";
      const bannerDown = manga.banner ? proxyUrl(manga.banner, ref, true, `${manga.titulo}_banner`) : "";
      const genresHtml = (manga.generos || []).map(g => `<span class="pill">${esc(g)}</span>`).join("");
      const metaHtml = Object.entries(manga.infos || {}).map(([k, v]) => `<div><div class="meta-item-label">${esc(k)}</div><div class="meta-item-val">${esc(v)}</div></div>`).join("");

      document.getElementById("details-content").innerHTML = `
        <div class="hero-panel">
          <div class="hero-banner-bg" style="${bannerProxied ? `background-image: url('${bannerProxied}')` : ""}">
            <div class="hero-banner-overlay"></div>
            <div class="hero-content">
              <div class="hero-cover-wrap">
                ${capaProxied ? `<img class="hero-cover" src="${capaProxied}" alt="${esc(manga.titulo)}" />` : `<div class="hero-cover card-no-img">Sem Capa</div>`}
              </div>
              <div class="hero-info">
                <div style="display:flex; gap:8px; align-items:center; flex-wrap:wrap; margin-bottom:8px;">
                  <span class="pill">${(manga.capitulos || []).length} capítulos</span>
                </div>
                <h1 class="hero-title">${esc(manga.titulo)}</h1>
                ${genresHtml ? `<div class="pill-row" style="margin-bottom:10px;">${genresHtml}</div>` : ""}
                <div class="hero-actions">
                  <button id="manga-favorite-btn" class="btn btn-sm btn-secondary" type="button" onclick="toggleCurrentMangaFavorite()">${ico("star")} ${isAccessValidated() ? "Favoritar" : "Favoritos Pró"}</button>
                  <button class="btn btn-sm btn-secondary" type="button" onclick="addCurrentMangaToCollection()">${ico("folder")} Adicionar à coleção</button>
                  <button class="btn btn-sm btn-secondary" type="button" onclick="copyCurrentMangaLink()">${ico("copy")} Copiar link da obra</button>
                  ${bannerProxied ? `<button class="btn btn-sm btn-accent" onclick='openImageModal("Banner - " + ${JSON.stringify(manga.titulo)}, ${JSON.stringify(bannerProxied)}, ${JSON.stringify(bannerDown)})'>${ico("img")} Ver Banner</button>` : ""}
                  ${bannerDown ? `<a class="btn btn-sm btn-success" href="${bannerDown}" download>${ico("dl")} Baixar Banner</a>` : ""}
                  ${capaDown ? `<a class="btn btn-sm btn-secondary" href="${capaDown}" download>${ico("dl")} Baixar Capa</a>` : ""}
                </div>
                ${manga.sinopse ? `<div class="synopsis">${esc(manga.sinopse)}</div>` : ""}
              </div>
            </div>
          </div>
          ${metaHtml ? `<div class="meta-grid">${metaHtml}</div>` : ""}
        </div>

        <section id="anime-adaptation-section" class="anime-adaptation hidden" aria-live="polite"></section>

        <div class="chapters-panel">
          <div class="chapters-toolbar">
            <div class="toolbar-group">
              <input id="cap-filter" class="search-input" style="min-width:200px; padding:8px 12px; font-size:0.9rem;" type="text" placeholder="Filtrar capítulo..." oninput="filterChapters()" />
              <button class="btn btn-sm btn-secondary" onclick="toggleOrder()">${ico("sort")} Inverter Ordem</button>
              <button id="view-toggle-btn" class="btn btn-sm btn-accent" onclick="toggleChapterView()">${ico("film")} Cards (Netflix)</button>
              <button class="btn btn-sm btn-secondary" onclick="selectAllChapters(true)">Marcar Todos</button>
              <button class="btn btn-sm btn-secondary" onclick="selectAllChapters(false)">Desmarcar</button>
            </div>
            <div class="toolbar-group">
              <input id="range-input" class="search-input" style="width:110px; padding:8px 10px; font-size:0.88rem;" type="text" placeholder="Ex: 1-10" />
              <button class="btn btn-sm btn-secondary" onclick="selectRange()">Faixa</button>
              <select id="batch-format" class="select-input" style="padding:7px 10px; font-size:0.88rem;">
                <option value="pdf">PDF</option>
                <option value="pdf_imagens" selected>PDF + Imagens</option>
                <option value="imagens">Apenas Imagens</option>
                <option value="zip">ZIP</option>
              </select>
              <span class="pill">Até ${isAccessValidated() ? PRO_CHAPTERS_PER_DOWNLOAD : FREE_CHAPTERS_PER_DOWNLOAD} capítulos por lote</span>
              <button class="btn btn-sm btn-success" onclick="downloadSelectedChapters()">${ico("dl")} Baixar Selecionados</button>
            </div>
          </div>
          <div id="chapters-pagination" class="section-header" style="margin: 0 0 12px 0; gap: 6px;"></div>
          <div id="chapters-list" class="chapters-list"></div>
        </div>

        <div id="chapter-reader" class="chapter-reader hidden">
          <div class="reader-toolbar">
            <button class="btn btn-sm btn-secondary" onclick="closeChapterReader()">← Voltar</button>
            <div>
              <div id="reader-title" class="reader-title"></div>
              <div id="reader-counter" class="reader-counter"></div>
              <div class="reader-shortcut-hint">← / → páginas · Deslize para trocar no celular · F tela cheia · Esc sair</div>
            </div>
            <div class="reader-toolbar-actions">
              <div class="reader-mode-options" role="group" aria-label="Modo de leitura">
                <button id="reader-mode-single-btn" class="btn btn-sm" type="button" aria-pressed="true" onclick="setReaderMode('single')">Página única</button>
                <button id="reader-mode-webtoon-btn" class="btn btn-sm btn-secondary" type="button" aria-pressed="false" onclick="setReaderMode('webtoon')">Webtoon</button>
              </div>
              <button id="reader-fullscreen-btn" class="btn btn-sm btn-secondary" type="button" onclick="toggleReaderFullscreen()">
                <svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" width="16" height="16" aria-hidden="true"><path d="M8 3H5a2 2 0 0 0-2 2v3"/><path d="M16 3h3a2 2 0 0 1 2 2v3"/><path d="M21 16v3a2 2 0 0 1-2 2h-3"/><path d="M3 16v3a2 2 0 0 0 2 2h3"/></svg>
                <span>Tela cheia</span>
              </button>
              <button id="reader-retry-btn" class="btn btn-sm btn-secondary hidden" onclick="retryChapterReader()">Tentar novamente</button>
            </div>
          </div>
          <div class="reader-controls reader-chapter-controls">
            <button id="reader-prev-chapter-btn" class="btn btn-secondary" onclick="changeReaderChapter(-1)">← Capítulo anterior</button>
            <button id="reader-next-chapter-btn" class="btn btn-secondary" onclick="changeReaderChapter(1)">Próximo capítulo →</button>
          </div>
          <div class="reader-controls reader-page-controls">
            <button id="reader-prev-btn" class="btn btn-secondary reader-page-prev" aria-label="Página anterior" title="Página anterior" onclick="changeReaderPage(-1)" disabled>&lt;</button>
            <button id="reader-next-btn" class="btn reader-page-next" aria-label="Próxima página" title="Próxima página" onclick="changeReaderPage(1)" disabled>&gt;</button>
          </div>
          <div id="reader-status" class="reader-status">Carregando capítulo...</div>
          <div id="reader-single-view">
            <div class="reader-image-frame" ontouchstart="readerTouchStartEvent(event)" ontouchend="readerTouchEndEvent(event)" ontouchcancel="readerTouchCancelEvent()">
              <img id="reader-image" class="reader-image hidden" alt="Página do capítulo" onload="readerImageLoaded()" onerror="readerImageFailed()" />
            </div>
          </div>
          <div id="reader-webtoon-view" class="reader-webtoon hidden"></div>
          <div class="reader-controls reader-page-controls">
            <button class="btn btn-secondary reader-page-prev" aria-label="Página anterior" title="Página anterior" onclick="changeReaderPage(-1)" disabled>&lt;</button>
            <button class="btn reader-page-next" aria-label="Próxima página" title="Próxima página" onclick="changeReaderPage(1)" disabled>&gt;</button>
          </div>
        </div>
      `;
      renderChaptersList();
      updateMangaShelfButtons();
      if (!currentMangaIsOffline) loadAnimeAdaptation(manga);
    }

    async function openChapterReader(nome, url, startPage = 0, offlinePath = null, countWebRead = true) {
      if (!currentManga) return;
      releaseDailyWebRead(chapterReader.webReadReservation);
      const reservation = !offlinePath && countWebRead ? reserveDailyWebRead() : { allowed: true, counted: false };
      if (!reservation.allowed) {
        if (reservation.reason === "limit") openReadLimitModal();
        return;
      }
      stopReaderProgressTracking();
      const requestId = chapterReader.requestId + 1;
      chapterReader = {
        name: nome,
        url,
        pages: [],
        index: Math.max(0, Number(startPage) || 0),
        requestId,
        offlinePath,
        webReadCounted: !offlinePath && (!countWebRead || isAccessValidated()),
        webReadReservation: reservation,
        prefetchedPages: new Set(),
      };
      readerTouchStart = null;
      const reader = document.getElementById("chapter-reader");
      reader.classList.remove("hidden");
      document.querySelector("#details-content .hero-panel")?.classList.add("hidden");
      document.querySelector("#details-content .chapters-panel")?.classList.add("hidden");
      const animePanel = document.getElementById("anime-adaptation-section");
      animePanel?.classList.add("hidden");
      destroyAnimePlayer();
      const animePlayerContainer = animePanel?.querySelector("#anime-player-container");
      if (animePlayerContainer) animePlayerContainer.innerHTML = "";
      const image = document.getElementById("reader-image");
      setReaderChrome(true);
      updateReaderModeButtons();
      document.getElementById("reader-title").textContent = `${currentManga.titulo} · ${nome}`;
      document.getElementById("reader-counter").textContent = "";
      const readerStatus = document.getElementById("reader-status");
      readerStatus.className = "reader-status";
      readerStatus.textContent = "Carregando capítulo...";
      document.getElementById("reader-single-view").classList.toggle("hidden", readerMode === "webtoon");
      const webtoonView = document.getElementById("reader-webtoon-view");
      webtoonView.classList.toggle("hidden", readerMode !== "webtoon");
      webtoonView.innerHTML = "";
      document.getElementById("reader-retry-btn").classList.add("hidden");
      updateReaderPageButtons();
      updateReaderChapterNavigation();
      image.classList.add("hidden");
      image.removeAttribute("src");
      if (isReaderFullscreen(reader)) reader.scrollTo({ top: 0, behavior: "smooth" });
      else window.scrollTo({ top: 0, behavior: "smooth" });
      try {
        let data = offlinePath ? await getCachedOfflineChapterPages(offlinePath) : null;
        if (!data) {
          const pagesUrl = offlinePath
            ? apiUrl(`/api/offline-chapter-pages?path=${encodeURIComponent(offlinePath)}`)
            : `/api/chapter-pages?url=${encodeURIComponent(url)}&source=${encodeURIComponent(currentManga.fonte)}`;
          const response = await fetch(pagesUrl);
          data = await response.json();
          if (!response.ok) throw new Error(data.detail || "Não foi possível carregar as páginas.");
        }
        if (requestId !== chapterReader.requestId) {
          releaseDailyWebRead(reservation);
          return;
        }
        const pages = Array.isArray(data.pages) ? data.pages : [];
        if (!pages.length) throw new Error("Nenhuma página encontrada neste capítulo.");
        const readResult = commitDailyWebRead(reservation);
        if (readResult !== true) {
          closeChapterReader();
          if (readResult === "limit") openReadLimitModal();
          return;
        }
        chapterReader.webReadCounted = !offlinePath;
        chapterReader.pages = pages;
        chapterReader.index = Math.min(chapterReader.index, chapterReader.pages.length - 1);
        renderReaderPage();
      } catch (err) {
        releaseDailyWebRead(reservation);
        if (requestId !== chapterReader.requestId) return;
        const status = document.getElementById("reader-status");
        status.classList.add("reader-error-host");
        renderErrorPanel(status, err, {
          title: "Não foi possível abrir este capítulo",
          message: "Confira a conexão ou tente novamente. Capítulos salvos neste dispositivo podem ser lidos offline.",
          compact: true
        });
        document.getElementById("reader-retry-btn").classList.remove("hidden");
      }
    }

    function renderReaderPage() {
      if (readerMode === "webtoon") {
        renderWebtoonPages();
        return;
      }
      stopReaderProgressTracking();
      document.getElementById("reader-single-view").classList.remove("hidden");
      const webtoonView = document.getElementById("reader-webtoon-view");
      webtoonView.classList.add("hidden");
      webtoonView.innerHTML = "";
      document.getElementById("reader-status").classList.remove("hidden");
      const image = document.getElementById("reader-image");
      const total = chapterReader.pages.length;
      if (!total) return;
      document.getElementById("reader-counter").textContent = `Página ${chapterReader.index + 1} de ${total}`;
      const status = document.getElementById("reader-status");
      status.className = "reader-status";
      status.textContent = "Carregando página...";
      document.getElementById("reader-retry-btn").classList.add("hidden");
      updateReaderPageButtons();
      image.classList.remove("hidden");
      image.src = readerPageUrl(chapterReader.index);
      prefetchPages(chapterReader.index);
      saveRecentChapterProgress();
    }

    function setReaderMode(mode) {
      if (!["single", "webtoon"].includes(mode) || readerMode === mode) return;
      const previousMode = readerMode;
      readerMode = mode;
      updateReaderModeButtons();
      if (!chapterReader.pages.length) {
        document.getElementById("reader-single-view").classList.toggle("hidden", readerMode === "webtoon");
        document.getElementById("reader-webtoon-view").classList.toggle("hidden", readerMode !== "webtoon");
        return;
      }
      renderReaderPage();
      if (previousMode === "webtoon" && readerMode === "single") {
        requestAnimationFrame(() => {
          document.getElementById("reader-single-view").scrollIntoView({ block: "start", behavior: "smooth" });
        });
      }
    }

    function updateReaderModeButtons() {
      [
        ["single", "reader-mode-single-btn"],
        ["webtoon", "reader-mode-webtoon-btn"]
      ].forEach(([mode, id]) => {
        const button = document.getElementById(id);
        if (!button) return;
        const active = readerMode === mode;
        button.classList.toggle("reader-mode-active", active);
        button.classList.toggle("btn-secondary", !active);
        button.setAttribute("aria-pressed", String(active));
      });
      const hint = document.querySelector(".reader-shortcut-hint");
      if (hint) {
        hint.textContent = readerMode === "webtoon"
          ? "Role verticalmente para ler · ← / → navegar páginas · F tela cheia · Esc sair"
          : "← / → páginas · Deslize para trocar no celular · F tela cheia · Esc sair";
      }
    }

    function renderWebtoonPages() {
      const total = chapterReader.pages.length;
      if (!total) return;
      stopReaderProgressTracking();
      const singleView = document.getElementById("reader-single-view");
      const webtoonView = document.getElementById("reader-webtoon-view");
      const status = document.getElementById("reader-status");
      singleView.classList.add("hidden");
      webtoonView.classList.remove("hidden");
      status.classList.add("hidden");
      document.getElementById("reader-retry-btn").classList.add("hidden");
      webtoonView.innerHTML = chapterReader.pages.map((_, index) => `
        <div class="reader-webtoon-page" data-page-index="${index}">
          <div class="reader-webtoon-loading">Carregando página ${index + 1}...</div>
          <img class="reader-image" src="${esc(readerPageUrl(index))}" alt="Página ${index + 1}" loading="lazy" decoding="async" onload="readerWebtoonImageLoaded(this)" onerror="readerWebtoonImageFailed(this)" />
          <div class="reader-webtoon-error hidden">Esta página não carregou. <button class="btn btn-sm btn-secondary" type="button" onclick="retryWebtoonPage(${index})">Tentar novamente</button></div>
        </div>
      `).join("");
      updateReaderPageButtons();
      document.getElementById("reader-counter").textContent = `Página ${chapterReader.index + 1} de ${total}`;
      observeWebtoonProgress();
      requestAnimationFrame(() => {
        const page = webtoonView.querySelector(`[data-page-index="${chapterReader.index}"]`);
        page?.scrollIntoView({ block: "start", behavior: "smooth" });
      });
      saveRecentChapterProgress();
    }

    function readerWebtoonImageLoaded(image) {
      image.classList.add("reader-webtoon-loaded");
      const page = image.closest(".reader-webtoon-page");
      page?.querySelector(".reader-webtoon-loading")?.classList.add("hidden");
      page?.querySelector(".reader-webtoon-error")?.classList.add("hidden");
    }

    function readerWebtoonImageFailed(image) {
      image.classList.remove("reader-webtoon-loaded");
      const page = image.closest(".reader-webtoon-page");
      page?.querySelector(".reader-webtoon-loading")?.classList.add("hidden");
      page?.querySelector(".reader-webtoon-error")?.classList.remove("hidden");
    }

    function retryWebtoonPage(index) {
      const page = document.querySelector(`#reader-webtoon-view [data-page-index="${index}"]`);
      const image = page?.querySelector("img");
      if (!image || !chapterReader.pages[index]) return;
      image.classList.remove("reader-webtoon-loaded");
      page.querySelector(".reader-webtoon-error")?.classList.add("hidden");
      page.querySelector(".reader-webtoon-loading")?.classList.remove("hidden");
      image.src = readerPageUrl(index);
    }

    function stopReaderProgressTracking() {
      readerProgressGeneration++;
      if (readerProgressObserver) {
        readerProgressObserver.disconnect();
        readerProgressObserver = null;
      }
      if (readerProgressScrollTarget && readerProgressScrollHandler) {
        readerProgressScrollTarget.removeEventListener("scroll", readerProgressScrollHandler);
      }
      readerProgressScrollTarget = null;
      readerProgressScrollHandler = null;
      if (readerProgressFrame) cancelAnimationFrame(readerProgressFrame);
      readerProgressFrame = 0;
      webtoonPageRatios.clear();
    }

    function observeWebtoonProgress() {
      stopReaderProgressTracking();
      const generation = readerProgressGeneration;
      const reader = document.getElementById("chapter-reader");
      const pages = document.querySelectorAll("#reader-webtoon-view .reader-webtoon-page");
      if (!pages.length) return;
      if ("IntersectionObserver" in window) {
        readerProgressObserver = new IntersectionObserver(entries => {
          if (generation !== readerProgressGeneration || readerMode !== "webtoon") return;
          entries.forEach(entry => {
            const index = Number(entry.target.dataset.pageIndex);
            if (entry.isIntersecting && entry.intersectionRatio > 0) webtoonPageRatios.set(index, entry.intersectionRatio);
            else webtoonPageRatios.delete(index);
          });
          let current = null;
          webtoonPageRatios.forEach((ratio, index) => {
            if (!current || ratio > current.ratio) current = { index, ratio };
          });
          if (current) updateWebtoonProgress(current.index);
        }, {
          root: isReaderFullscreen(reader) ? reader : null,
          threshold: [0, 0.25, 0.5, 0.75, 1]
        });
        pages.forEach(page => readerProgressObserver.observe(page));
        return;
      }
      readerProgressScrollTarget = isReaderFullscreen(reader) ? reader : window;
      readerProgressScrollHandler = () => {
        if (readerProgressFrame) cancelAnimationFrame(readerProgressFrame);
        readerProgressFrame = requestAnimationFrame(() => {
          readerProgressFrame = 0;
          if (generation !== readerProgressGeneration || readerMode !== "webtoon") return;
          const viewportTop = readerProgressScrollTarget === reader ? reader.getBoundingClientRect().top : 0;
          let closest = null;
          pages.forEach(page => {
            const distance = Math.abs(page.getBoundingClientRect().top - viewportTop);
            if (!closest || distance < closest.distance) {
              closest = { index: Number(page.dataset.pageIndex), distance };
            }
          });
          if (closest) updateWebtoonProgress(closest.index);
        });
      };
      readerProgressScrollTarget.addEventListener("scroll", readerProgressScrollHandler, { passive: true });
      readerProgressScrollHandler();
    }

    function updateWebtoonProgress(index) {
      if (!Number.isInteger(index) || index < 0 || index >= chapterReader.pages.length || index === chapterReader.index) return;
      chapterReader.index = index;
      document.getElementById("reader-counter").textContent = `Página ${index + 1} de ${chapterReader.pages.length}`;
      saveRecentChapterProgress();
    }

    function readerPageUrl(index) {
      const page = chapterReader.pages[index];
      if (!page) return "";
      return chapterReader.offlinePath
        ? localApiUrl(`/api/file?path=${encodeURIComponent(page)}`)
        : proxyUrl(page, currentManga?.fonte === "GoMangas" ? "https://gomangas.com/" : chapterReader.url);
    }

    function prefetchPages(centerIndex, radius = 3) {
      const pages = chapterReader.pages;
      if (!Array.isArray(pages) || !pages.length) return;
      const start = Math.max(0, centerIndex - radius);
      const end = Math.min(pages.length - 1, centerIndex + radius);
      for (let index = start; index <= end; index++) {
        if (index === centerIndex || chapterReader.prefetchedPages.has(index)) continue;
        const src = readerPageUrl(index);
        if (!src) continue;
        chapterReader.prefetchedPages.add(index);
        const image = new Image();
        image.decoding = "async";
        image.src = src;
      }
    }

    function readerTouchStartEvent(event) {
      if (event.touches.length !== 1) {
        readerTouchStart = null;
        return;
      }
      const touch = event.touches[0];
      readerTouchStart = { x: touch.clientX, y: touch.clientY, time: Date.now() };
    }

    function readerTouchEndEvent(event) {
      if (readerMode !== "single" || !readerTouchStart || event.changedTouches.length !== 1) {
        readerTouchStart = null;
        return;
      }
      const start = readerTouchStart;
      readerTouchStart = null;
      const touch = event.changedTouches[0];
      const deltaX = touch.clientX - start.x;
      const deltaY = touch.clientY - start.y;
      if (Date.now() - start.time > 700 || Math.abs(deltaX) < 55 || Math.abs(deltaX) < Math.abs(deltaY) * 1.25) return;
      changeReaderPage(deltaX < 0 ? 1 : -1);
    }

    function readerTouchCancelEvent() {
      readerTouchStart = null;
    }

    function updateReaderPageButtons() {
      const total = chapterReader.pages.length;
      document.querySelectorAll(".reader-page-controls").forEach(controls => {
        controls.classList.toggle("hidden", readerMode === "webtoon");
      });
      document.querySelectorAll(".reader-page-prev").forEach(button => {
        button.disabled = total === 0 || chapterReader.index === 0;
      });
      document.querySelectorAll(".reader-page-next").forEach(button => {
        button.disabled = total === 0 || chapterReader.index >= total - 1;
      });
    }

    function readerImageLoaded() {
      const status = document.getElementById("reader-status");
      status.className = "reader-status";
      status.textContent = "";
    }

    function readerImageFailed() {
      document.getElementById("reader-image").classList.add("hidden");
      const status = document.getElementById("reader-status");
      status.classList.add("reader-error-host");
      renderErrorPanel(status, new Error("Falha ao carregar o arquivo de imagem da página."), {
        kind: navigator.onLine ? "network" : "offline",
        title: "Esta página não carregou",
        message: "Verifique sua conexão ou tente carregar o capítulo novamente.",
        compact: true
      });
      document.getElementById("reader-retry-btn").classList.remove("hidden");
    }

    function retryChapterReader() {
      openChapterReader(chapterReader.name, chapterReader.url, chapterReader.index, chapterReader.offlinePath, !chapterReader.webReadCounted);
    }

    function updateReaderChapterNavigation() {
      const chapters = [...(currentManga?.capitulos || [])].sort((a, b) => Number(a.num || 0) - Number(b.num || 0));
      const index = chapters.findIndex(chapter => chapter.url === chapterReader.url);
      document.getElementById("reader-prev-chapter-btn").classList.toggle("hidden", index <= 0);
      document.getElementById("reader-next-chapter-btn").classList.toggle("hidden", index < 0 || index >= chapters.length - 1);
    }

    function changeReaderChapter(delta) {
      const chapters = [...(currentManga?.capitulos || [])].sort((a, b) => Number(a.num || 0) - Number(b.num || 0));
      const index = chapters.findIndex(chapter => chapter.url === chapterReader.url);
      const chapter = chapters[index + delta];
      if (index < 0 || !chapter) return;
      const downloaded = findDownloadedChapter(chapter);
      if (downloaded?.type === "folder") {
        openChapterReader(chapter.nome, chapter.url, 0, downloaded.rel_path, false);
        return;
      }
      if (currentMangaIsOffline) {
        showToast("O próximo capítulo não está salvo como páginas neste dispositivo.");
        return;
      }
      openChapterReader(chapter.nome, chapter.url);
    }

    function changeReaderPage(delta) {
      const next = chapterReader.index + delta;
      if (next < 0 || next >= chapterReader.pages.length) return;
      if (readerMode === "webtoon") {
        document.querySelector(`#reader-webtoon-view [data-page-index="${next}"]`)
          ?.scrollIntoView({ block: "start", behavior: "smooth" });
        return;
      }
      chapterReader.index = next;
      renderReaderPage();
      const reader = document.getElementById("chapter-reader");
      if (isReaderFullscreen(reader)) reader.scrollTo({ top: 0, behavior: "smooth" });
      else window.scrollTo({ top: 0, behavior: "smooth" });
    }

    function closeChapterReader() {
      releaseDailyWebRead(chapterReader.webReadReservation);
      chapterReader.requestId++;
      stopReaderProgressTracking();
      readerTouchStart = null;
      setReaderChrome(false);
      document.getElementById("chapter-reader").classList.add("hidden");
      document.getElementById("reader-webtoon-view").innerHTML = "";
      document.querySelector("#details-content .hero-panel")?.classList.remove("hidden");
      document.querySelector("#details-content .chapters-panel")?.classList.remove("hidden");
      const animePanel = document.getElementById("anime-adaptation-section");
      if (animePanel?.children.length) {
        animePanel.classList.remove("hidden");
        if (animePlayerCandidates.length) startAnimeVideoCandidate(animePlayerRequestId);
      }
      document.getElementById("chapters-list").scrollIntoView({ behavior: "smooth", block: "start" });
    }

    function setReaderChrome(isReading) {
      if (!isReading) {
        exitReaderFullscreenForNavigation();
        stopReaderProgressTracking();
      }
      document.getElementById("search-form")?.classList.toggle("hidden", isReading);
      document.getElementById("details-back-btn")?.classList.toggle("hidden", isReading);
    }

    function isReaderFullscreen(reader = document.getElementById("chapter-reader")) {
      return Boolean(reader && (document.fullscreenElement === reader || reader.classList.contains("reader-expanded-mode")));
    }

    function setReaderExpandedMode(enabled) {
      const reader = document.getElementById("chapter-reader");
      if (!reader) return;
      reader.classList.toggle("reader-expanded-mode", enabled);
      document.body.classList.toggle("reader-expanded-active", enabled);
      updateReaderFullscreenButton();
      if (enabled && readerMode === "webtoon") {
        requestAnimationFrame(() => {
          document.querySelector(`#reader-webtoon-view [data-page-index="${chapterReader.index}"]`)
            ?.scrollIntoView({ block: "start" });
        });
      }
    }

    function exitReaderFullscreenForNavigation() {
      const reader = document.getElementById("chapter-reader");
      if (!reader) return;
      if (reader.classList.contains("reader-expanded-mode")) setReaderExpandedMode(false);
      if (document.fullscreenElement === reader && typeof document.exitFullscreen === "function") {
        document.exitFullscreen().catch(error => showToast(error.message || "Não foi possível sair da tela cheia."));
      }
    }

    async function toggleReaderFullscreen() {
      const reader = document.getElementById("chapter-reader");
      if (!reader || !isChapterReaderOpen()) return;
      if (document.fullscreenElement === reader) {
        try {
          await document.exitFullscreen();
        } catch (error) {
          showToast(error.message || "Não foi possível sair da tela cheia.");
        }
        return;
      }
      if (reader.classList.contains("reader-expanded-mode")) {
        setReaderExpandedMode(false);
        return;
      }
      if (typeof reader.requestFullscreen === "function") {
        try {
          await reader.requestFullscreen();
          return;
        } catch (error) {
          showToast("A tela cheia nativa não está disponível; usando o modo de leitura ampliado.");
        }
      }
      setReaderExpandedMode(true);
    }

    function updateReaderFullscreenButton() {
      const button = document.getElementById("reader-fullscreen-btn");
      if (!button) return;
      const reader = document.getElementById("chapter-reader");
      const isFullscreen = isReaderFullscreen(reader);
      const label = isFullscreen ? "Sair da tela cheia" : "Tela cheia";
      button.querySelector("span").textContent = label;
      button.setAttribute("aria-label", label);
      button.title = label;
      if (readerMode === "webtoon" && !reader.classList.contains("hidden")) observeWebtoonProgress();
    }

    function handleReaderKeyboardShortcuts(event) {
      if (!isChapterReaderOpen() || event.defaultPrevented || event.repeat || event.altKey || event.ctrlKey || event.metaKey) return;
      const target = event.target;
      if (target?.isContentEditable || ["INPUT", "TEXTAREA", "SELECT"].includes(target?.tagName)) return;
      if (event.key === "Escape" && document.getElementById("chapter-reader").classList.contains("reader-expanded-mode")) {
        event.preventDefault();
        setReaderExpandedMode(false);
      } else if (event.key === "ArrowLeft") {
        event.preventDefault();
        changeReaderPage(-1);
      } else if (event.key === "ArrowRight") {
        event.preventDefault();
        changeReaderPage(1);
      } else if (event.key.toLowerCase() === "f") {
        event.preventDefault();
        toggleReaderFullscreen();
      }
    }

    document.addEventListener("keydown", handleReaderKeyboardShortcuts);
    document.addEventListener("fullscreenchange", updateReaderFullscreenButton);

    async function resumeRecentChapter(mangaUrl, fonte, nome, chapterUrl, pageIndex) {
      await openManga(mangaUrl, fonte, "home");
      if (!currentManga) return;
      const chapter = (currentManga.capitulos || []).find(item => item.url === chapterUrl);
      const chapterName = chapter?.nome || nome;
      const resolvedChapterUrl = chapter?.url || chapterUrl;
      const downloaded = chapter ? findDownloadedChapter(chapter) : null;
      if (downloaded?.type === "folder") {
        await openChapterReader(chapterName, resolvedChapterUrl, pageIndex, downloaded.rel_path, false);
      } else if (currentMangaIsOffline) {
        showToast("Este capítulo não está salvo como páginas neste dispositivo.");
      } else {
        await openChapterReader(chapterName, resolvedChapterUrl, pageIndex);
      }
    }

    function filterChapters() {
      if (!currentManga) return;
      const term = (document.getElementById("cap-filter").value || "").toLowerCase().trim();
      const base = [...(currentManga.capitulos || [])];
      if (!chaptersAsc) base.reverse();
      chapterPage = 1;
      filteredChapters = term ? base.filter(c => c.nome.toLowerCase().includes(term)) : base;
      renderChaptersList();
    }

    function toggleOrder() {
      chaptersAsc = !chaptersAsc;
      filterChapters();
    }

    function toggleChapterView() {
      chapterViewMode = chapterViewMode === "slides" ? "list" : "slides";
      const btn = document.getElementById("view-toggle-btn");
      if (btn) btn.innerHTML = chapterViewMode === "slides" ? `${ico("film")} Cards (Netflix)` : `${ico("list")} Lista`;
      renderChaptersList();
    }

    function setChapterPage(pg) {
      chapterPage = pg;
      renderChaptersList();
    }

    function findDownloadedChapter(chapter) {
      if (!currentOfflineWork || !chapter.url) return null;
      let slug = chapter.url.replace(/\/+$/, "").split("/").pop() || "";
      try { slug = decodeURIComponent(slug); } catch (_) {}
      slug = slug.toLowerCase();
      const matches = (currentOfflineWork.items || []).filter(item => {
        const pathName = (item.rel_path || item.name || "").replace(/\\/g, "/").split("/").pop().toLowerCase();
        const stem = item.type === "folder" ? pathName : pathName.replace(/\.[^.]+$/, "");
        if (item.type === "folder") return stem === slug || stem.startsWith(`${slug}_copia_`);
        return stem.endsWith(`_${slug}`) || stem.includes(`_${slug}_copia_`);
      });
      const priority = { folder: 0, pdf: 1, zip: 2 };
      matches.sort((a, b) => (priority[a.type] ?? 3) - (priority[b.type] ?? 3));
      return matches[0] || null;
    }

    function chapterActionsHtml(chapter) {
      const downloaded = findDownloadedChapter(chapter);
      if (currentMangaIsOffline) {
        if (!downloaded) return `<span class="pill">Não baixado neste dispositivo</span>`;
        if (downloaded.type === "folder") {
          return `<button class="btn btn-sm btn-accent" onclick='openChapterReader(${JSON.stringify(chapter.nome)}, ${JSON.stringify(chapter.url)}, 0, ${JSON.stringify(downloaded.rel_path)}, false)'>Abrir offline</button>`;
        }
        return `<a class="btn btn-sm btn-accent" href="${apiUrl(`/api/file?path=${encodeURIComponent(downloaded.rel_path)}`)}" target="_blank" rel="noopener" data-offline-file-path="${esc(downloaded.rel_path)}" onclick="openOfflineFile(event, this.dataset.offlineFilePath, ${downloaded.type !== "pdf"})">Abrir ${esc(downloaded.type.toUpperCase())}</a>`;
      }
      const readButton = `<button class="btn btn-sm btn-accent" onclick='openChapterReader(${JSON.stringify(chapter.nome)}, ${JSON.stringify(chapter.url)})'>Ler</button>`;
      if (!downloaded) {
        return `${readButton}<button class="btn btn-sm btn-success" onclick='downloadSingleChapter(${JSON.stringify(chapter.nome)}, ${JSON.stringify(chapter.url)})'>${ico("dl")} Baixar</button>`;
      }
      const openButton = downloaded.type === "folder"
        ? `<button class="btn btn-sm btn-accent" onclick='openChapterReader(${JSON.stringify(chapter.nome)}, ${JSON.stringify(chapter.url)}, 0, ${JSON.stringify(downloaded.rel_path)})'>Abrir</button>`
        : `<a class="btn btn-sm btn-accent" href="${apiUrl(`/api/file?path=${encodeURIComponent(downloaded.rel_path)}`)}" target="_blank" rel="noopener" data-offline-file-path="${esc(downloaded.rel_path)}" onclick="openOfflineFile(event, this.dataset.offlineFilePath, ${downloaded.type !== "pdf"})">Abrir</a>`;
      return `${readButton}${openButton}<button class="btn btn-sm btn-success" onclick='downloadSingleChapter(${JSON.stringify(chapter.nome)}, ${JSON.stringify(chapter.url)}, true)'>${ico("dl")} Baixar outra cópia</button>`;
    }

    function renderChaptersList() {
      disconnectChapterPreviewObserver();
      const container = document.getElementById("chapters-list");
      const pagBar = document.getElementById("chapters-pagination");
      if (!filteredChapters.length) {
        if (pagBar) pagBar.innerHTML = "";
        container.innerHTML = `<div class="empty-state">Nenhum capítulo encontrado.</div>`;
        return;
      }
      const totalPages = Math.max(1, Math.ceil(filteredChapters.length / chapterPageSize));
      if (chapterPage > totalPages) chapterPage = totalPages;
      const startIdx = (chapterPage - 1) * chapterPageSize;
      const pageItems = filteredChapters.slice(startIdx, startIdx + chapterPageSize);
      if (pagBar) {
        if (totalPages > 1) {
          let pills = [];
          for (let pg = 1; pg <= totalPages; pg++) {
            const a = (pg - 1) * chapterPageSize + 1;
            const b = Math.min(pg * chapterPageSize, filteredChapters.length);
            pills.push(`<button class="pill ${pg === chapterPage ? 'active' : ''}" onclick="setChapterPage(${pg})" style="cursor:pointer; padding:6px 12px; ${pg === chapterPage ? 'background:var(--primary); color:#fff;' : ''}">${a}-${b}</button>`);
          }
          pagBar.innerHTML = `<div style="display:flex; gap:6px; flex-wrap:wrap;">${pills.join('')}</div>`;
        } else { pagBar.innerHTML = ""; }
      }
      if (chapterViewMode === "slides") {
        container.innerHTML = `<div class="slides-track">` + pageItems.map((c, idx) => `
          <div class="netflix-card" data-preview-url="${esc(c.url)}">
            <div class="netflix-thumb">
              <span class="preview-status" style="font-size:0.75rem; color:var(--muted);">Carregando pág. 2...</span>
              <input type="checkbox" class="cap-checkbox netflix-cb" id="cap-cb-${idx}" data-url="${esc(c.url)}" data-nome="${esc(c.nome)}" />
              <span class="netflix-badge">...</span>
            </div>
            <div class="netflix-body">
              <label class="netflix-title" for="cap-cb-${idx}" title="${esc(c.nome)}">${esc(c.nome)}</label>
              <div class="chapter-card-actions">
                ${chapterActionsHtml(c)}
              </div>
            </div>
          </div>`).join("") + `</div>`;
        observePreviews();
        return;
      }
      container.innerHTML = pageItems.map((c, idx) => `
        <div class="chapter-row">
          <div class="chapter-left">
            <input type="checkbox" class="cap-checkbox" id="cap-cb-${idx}" data-url="${esc(c.url)}" data-nome="${esc(c.nome)}" />
            <label for="cap-cb-${idx}">${esc(c.nome)}</label>
          </div>
          <div class="chapter-card-actions">
            ${chapterActionsHtml(c)}
          </div>
        </div>
      `).join("");
    }

    function observePreviews() {
      disconnectChapterPreviewObserver();
      if (!("IntersectionObserver" in window)) return;
      const cards = document.querySelectorAll(".netflix-card[data-preview-url]");
      const generation = chapterPreviewGeneration;
      chapterPreviewObserver = new IntersectionObserver((entries) => {
        entries.forEach(async (ent) => {
          if (!ent.isIntersecting) return;
          const card = ent.target;
          if (generation !== chapterPreviewGeneration || !card.isConnected) return;
          chapterPreviewObserver?.unobserve(card);
          const capUrl = card.dataset.previewUrl;
          const thumb = card.querySelector(".netflix-thumb");
          const badge = card.querySelector(".netflix-badge");
          const st = card.querySelector(".preview-status");
          try {
            const r = await fetch(`/api/chapter-preview?url=${encodeURIComponent(capUrl)}&source=${encodeURIComponent(currentManga?.fonte || "")}`);
            const d = await r.json();
            if (generation !== chapterPreviewGeneration || !card.isConnected) return;
            if (badge) badge.textContent = d.total_pages ? `${d.total_pages} págs` : "?";
            if (d.first_page && thumb) {
              const ref = currentManga?.fonte === "GoMangas" ? "https://gomangas.com/" : capUrl;
              const img = document.createElement("img");
              img.src = proxyUrl(d.first_page, ref);
              img.loading = "lazy";
              if (st) st.remove();
              thumb.prepend(img);
            } else if (st) { st.textContent = "Sem prévia"; }
          } catch (_) {
            if (generation === chapterPreviewGeneration && card.isConnected && st) st.textContent = "Sem prévia";
          }
        });
      }, { root: null, rootMargin: "150px", threshold: 0.05 });
      cards.forEach(c => chapterPreviewObserver.observe(c));
    }

    function disconnectChapterPreviewObserver() {
      chapterPreviewGeneration++;
      if (!chapterPreviewObserver) return;
      chapterPreviewObserver.disconnect();
      chapterPreviewObserver = null;
    }

    function selectAllChapters(checked) {
      document.querySelectorAll(".cap-checkbox").forEach(cb => cb.checked = checked);
    }

    function selectRange() {
      const raw = (document.getElementById("range-input").value || "").trim();
      const m = raw.match(/^(\d+)\s*-\s*(\d+)$/);
      if (!m) { showToast("Use o formato: 1-10"); return; }
      const start = parseInt(m[1], 10), end = parseInt(m[2], 10);
      document.querySelectorAll(".cap-checkbox").forEach((cb, i) => {
        const pos = i + 1;
        cb.checked = (pos >= Math.min(start, end) && pos <= Math.max(start, end));
      });
      showToast(`Faixa ${start}-${end} selecionada.`);
    }

    async function downloadSingleChapter(nome, url, novaCopia = false) {
      if (!currentManga) return;
      const fmt = document.getElementById("batch-format")?.value || "pdf";
      await startDownloadJob(currentManga.titulo, currentManga.fonte, fmt, [{ nome, url }], novaCopia);
    }

    const FREE_CHAPTERS_PER_DOWNLOAD = 5;
    const PRO_CHAPTERS_PER_DOWNLOAD = 15;

    async function downloadSelectedChapters() {
      if (!currentManga) return;
      const fmt = document.getElementById("batch-format")?.value || "pdf";
      const selecionados = [];
      document.querySelectorAll(".cap-checkbox:checked").forEach(cb => {
        selecionados.push({ nome: cb.dataset.nome, url: cb.dataset.url });
      });
      if (!selecionados.length) { showToast("Selecione ao menos um capítulo."); return; }
      const limit = isAccessValidated() ? PRO_CHAPTERS_PER_DOWNLOAD : FREE_CHAPTERS_PER_DOWNLOAD;
      if (selecionados.length > limit) {
        openDownloadLimitModal(selecionados.length);
        return;
      }
      await startDownloadJob(currentManga.titulo, currentManga.fonte, fmt, selecionados);
    }

    async function downloadDirect(e) {
      e.preventDefault();
      const url = document.getElementById("direct-url").value.trim();
      const titulo = document.getElementById("direct-title").value.trim() || "Download_Direto";
      const fmt = document.getElementById("direct-format").value;
      const fonte = url.includes("gomangas.com") ? "GoMangas" : "MangaLivre";
      const nomeCap = url.replace(/\/+$/, "").split("/").pop() || "capitulo";
      await startDownloadJob(titulo, fonte, fmt, [{ nome: nomeCap, url }]);
    }

    async function startDownloadJob(manga_titulo, fonte, formato, capitulos, novaCopia = false) {
      const limit = isAccessValidated() ? PRO_CHAPTERS_PER_DOWNLOAD : FREE_CHAPTERS_PER_DOWNLOAD;
      if (!capitulos.length) {
        showToast("Selecione ao menos um capítulo para baixar.");
        return null;
      }
      if (capitulos.length > limit) {
        openDownloadLimitModal(capitulos.length);
        return null;
      }
      if (currentManga && normalizeMangaTitle(currentManga.titulo) === normalizeMangaTitle(manga_titulo)) {
        try {
          await saveOfflineWorkRecord(currentManga);
        } catch (error) {
          showToast(`Os detalhes da obra não foram salvos offline: ${error.message}`);
        }
      }
      try {
        const res = await fetch("/api/download", {
          method: "POST", headers: { "Content-Type": "application/json" },
          body: JSON.stringify({
            manga_titulo,
            fonte,
            formato,
            capitulos,
            nova_copia: novaCopia,
            token: isAccessValidated() ? getShelfCredential() : null
          })
        });
        if (!res.ok) {
          const err = await res.json();
          if (res.status === 400 && String(err.detail || "").includes("capítulos por lote")) {
            if (isAccessValidated()) {
              accessValidated = false;
              accessSessionRejected = true;
              updateAccessStatus();
            }
            openDownloadLimitModal(capitulos.length);
            return null;
          }
          throw new Error(err.detail || "Erro");
        }
        const data = await res.json();
        showToast(`Download iniciado (${capitulos.length} cap(s))!`);
        refreshTasks();
        return data.task_id;
      } catch (err) { showToast("Erro: " + err.message); }
    }

    function openImageModal(title, imgUrl, downloadUrl) {
      document.getElementById("modal-title").textContent = title;
      document.getElementById("modal-img").src = imgUrl;
      const dl = document.getElementById("modal-download-btn");
      if (downloadUrl) { dl.href = downloadUrl; dl.classList.remove("hidden"); }
      else { dl.classList.add("hidden"); }
      document.getElementById("image-modal").classList.remove("hidden");
    }

    function closeModal() {
      document.getElementById("image-modal").classList.add("hidden");
      document.getElementById("modal-img").src = "";
    }

    async function refreshTasks() {
      try {
        const res = await fetch("/api/tasks");
        if (!res.ok) {
          const errorData = await res.json().catch(() => ({}));
          throw new Error(errorData.detail || `Falha ao carregar downloads (HTTP ${res.status}).`);
        }
        const data = await res.json();
        const tasks = data.tasks || [];
        taskFetchFailed = false;
        const activeCount = tasks.filter(t => t.status === "running" || t.status === "queued").length;
        document.getElementById("tasks-badge").textContent = activeCount > 0 ? activeCount : tasks.length;
        renderTasks(tasks);
        const completedTasks = tasks.filter(t => (t.status === "completed" || t.status === "partial") && t.files?.length);
        const now = Date.now();
        const newCompletedTasks = completedTasks.filter(t =>
          !refreshedDownloadTasks.has(t.id) && now >= (downloadCacheRetryAt.get(t.id) || 0)
        );
        if (newCompletedTasks.length) {
          await loadHomeLibrary();
          for (const task of newCompletedTasks) {
            const downloadedWork = findDownloadedManga(task.manga_titulo);
            try {
              if (!downloadedWork) throw new Error("Os arquivos concluídos ainda não apareceram na Biblioteca.");
              const cachedFiles = await cacheOfflineLibraryWork(downloadedWork);
              await ensureOfflineWorkDetails(downloadedWork.manga);
              refreshedDownloadTasks.add(task.id);
              downloadCacheRetryAt.delete(task.id);
              showToast(`${downloadedWork.manga}: arquivos preparados para uso offline (${cachedFiles} novos).`);
              const sameWorkActive = tasks.some(other =>
                normalizeMangaTitle(other.manga_titulo) === normalizeMangaTitle(task.manga_titulo) &&
                (other.status === "queued" || other.status === "running")
              );
              if (!sameWorkActive) {
                try {
                  await removeTemporaryServerWork(downloadedWork.manga);
                } catch (cleanupError) {
                  console.warn("A cópia do servidor não pôde ser removida após o cache local.", cleanupError);
                }
              }
            } catch (error) {
              downloadCacheRetryAt.set(task.id, Date.now() + 30000);
              showToast(`Download concluído, mas não foi possível salvar tudo offline: ${error.message}`);
            }
          }
          loadHomeHistory();
          loadRecentChapterHistory();
          if (currentManga) {
            currentOfflineWork = findDownloadedManga(currentOfflineWork?.manga || currentManga.titulo);
            renderChaptersList();
          }
        }
      } catch (error) {
        if (!taskFetchFailed) {
          console.error("Não foi possível atualizar a fila de downloads.", error);
          const container = document.getElementById("tasks-list");
          let errorHost = document.getElementById("tasks-fetch-error");
          if (!errorHost) {
            errorHost = document.createElement("div");
            errorHost.id = "tasks-fetch-error";
            container.prepend(errorHost);
          }
          renderErrorPanel(errorHost, error, {
            title: "A fila de downloads não respondeu",
            message: "Verifique a conexão com o Syndra. Os arquivos já salvos continuam na Biblioteca.",
            compact: true,
            retryLabel: "Tentar novamente",
            retry: () => refreshTasks()
          });
        }
        taskFetchFailed = true;
      }
    }

    function renderTasks(tasks) {
      const container = document.getElementById("tasks-list");
      if (!tasks.length) { container.innerHTML = `<div class="empty-state">Nenhum download na fila.</div>`; return; }
      container.innerHTML = tasks.map(t => {
        const pct = t.total_pages > 0 ? Math.round((t.page_index / t.total_pages) * 100) : (t.status === "completed" ? 100 : 0);
        const filesHtml = (t.files || []).map(f => f.type === "pdf" || f.type === "zip" ? `<a class="btn btn-sm btn-success" href="${apiUrl(`/api/file?path=${encodeURIComponent(f.rel_path)}`)}" download data-offline-file-path="${esc(f.rel_path)}" onclick="openOfflineFile(event, this.dataset.offlineFilePath, true)">${ico("dl")} ${esc(f.name)}</a>` : `<span class="pill">${ico("folder")} ${esc(f.name)}</span>`).join("");
        return `
          <div class="task-card">
            <div class="task-top">
              <div><strong>${esc(t.manga_titulo)}</strong> <span class="pill" style="margin-left:6px;">${esc(t.formato.toUpperCase())}</span></div>
              <div style="display:flex; gap:8px; align-items:center;">
                <span class="status-pill st-${esc(t.status)}">${esc(t.status)}</span>
                ${t.status !== "running" ? `<button class="btn btn-sm btn-danger" onclick="deleteTask('${esc(t.id)}')">Remover</button>` : ""}
              </div>
            </div>
            <div style="color: var(--muted); font-size:0.88rem; margin-top:6px;">${esc(t.message)} ${t.total_pages ? `(${t.page_index}/${t.total_pages} págs)` : ""}</div>
            <div class="progress-bar"><div class="progress-fill" style="width:${pct}%"></div></div>
            ${filesHtml ? `<div style="display:flex; flex-wrap:wrap; gap:8px; margin-top:8px;">${filesHtml}</div>` : ""}
          </div>
        `;
      }).join("");
    }

    async function deleteTask(id) {
      await fetch(`/api/tasks/${encodeURIComponent(id)}`, { method: "DELETE" });
      refreshTasks();
    }

    // ===================== DESCOBRIR (destaques + feed infinito) =====================
    const feed = { page: 0, pageOffset: 0, loading: false, done: false, error: false, gen: 0, seen: new Set(), cardsRendered: 0, started: false, observer: null };
    const feedItems = {};
    const homeFeedItems = {};
    const hero = { items: [], idx: 0, timer: null, paused: false };
    const briefCache = {};
    const briefQueue = [];
    let briefActive = 0;

    function refFor(fonte) { return fonte === "GoMangas" ? "https://gomangas.com/" : "https://mangalivre.to/"; }

    function fetchBrief(item) {
      return new Promise(resolve => { briefQueue.push({ item, resolve }); pumpBrief(); });
    }

    function pumpBrief() {
      while (briefActive < 3 && briefQueue.length) {
        const job = briefQueue.shift();
        const cached = briefCache[job.item.url];
        if (cached) { job.resolve(cached); continue; }
        briefActive++;
        fetch(`/api/brief?url=${encodeURIComponent(job.item.url)}&source=${encodeURIComponent(job.item.fonte || "")}`)
          .then(r => r.ok ? r.json() : null)
          .catch(() => null)
          .then(d => { if (d) briefCache[job.item.url] = d; briefActive--; job.resolve(d); pumpBrief(); });
      }
    }

    function tagsHtml(it) {
      const tags = [];
      if (it.novo) tags.push(`<span class="pill tag-new">Novo</span>`);
      if (it.tipo) tags.push(`<span class="pill">${esc(it.tipo)}</span>`);
      if (it.ultimo_capitulo) tags.push(`<span class="pill">${esc(it.ultimo_capitulo)}</span>`);
      return tags.join("");
    }

    function buildHero(items) {
      const box = document.getElementById("hero-carousel");
      hero.items = items;
      hero.idx = 0;
      box.classList.remove("hidden");
      box.innerHTML = items.map((it, i) => {
        const isAnime = it.kind === "anime";
        const ref = refFor(it.fonte);
        const cover = isAnime
          ? (it.cover || it.banner || "")
          : it.capa ? proxyUrl(it.capa, ref) : "";
        const tags = isAnime
          ? `<span class="pill tag-anime">Anime</span>${it.year ? `<span class="pill">${esc(it.year)}</span>` : ""}${it.score ? `<span class="pill">★ ${(it.score / 10).toFixed(1)}</span>` : ""}`
          : tagsHtml(it);
        const action = isAnime
          ? `openAnimeFromHome(${Number(it.id)})`
          : `openManga(${JSON.stringify(it.url)}, ${JSON.stringify(it.fonte)}, "home")`;
        return `
          <div class="hc-slide ${i === 0 ? "active" : ""}">
            <div class="hc-bg" id="hc-bg-${i}" style="${cover ? `background-image:url('${cover}')` : ""}"></div>
            <div class="hc-shade"></div>
            <div class="hc-content">
              ${cover ? `<img class="hc-cover" src="${cover}" alt="${esc(it.titulo)}" />` : ""}
              <div class="hc-info">
                <div class="hc-kicker">${isAnime ? "Anime em destaque" : "Em destaque"}</div>
                <div class="hc-title">${esc(it.titulo)}</div>
                <div class="hc-tags" id="hc-tags-${i}">${tags}</div>
                <div class="hc-desc" id="hc-desc-${i}">${isAnime ? esc(String(it.description || "").replace(/<[^>]*>/g, " ").replace(/\s+/g, " ").trim() || "Sinopse não disponível.") : "Carregando descrição..."}</div>
                <button class="btn" onclick='${action}'>${isAnime ? "Ver anime" : "Ver obra"} →</button>
              </div>
            </div>
          </div>`;
      }).join("") + `
        <button class="hc-arrow hc-prev" onclick="heroGo(hero.idx - 1)" aria-label="Anterior">‹</button>
        <button class="hc-arrow hc-next" onclick="heroGo(hero.idx + 1)" aria-label="Próximo">›</button>
        <div class="hc-dots">${items.map((_, i) => `<button class="hc-dot ${i === 0 ? "active" : ""}" onclick="heroGo(${i})" aria-label="Destaque ${i + 1}"></button>`).join("")}</div>`;
      items.forEach((it, i) => {
        if (it.kind === "anime") return;
        fetchBrief(it).then(d => {
          const desc = document.getElementById(`hc-desc-${i}`);
          if (!desc) return;
          desc.textContent = (d && d.sinopse) || "Sem descrição disponível.";
          if (!d) return;
          const tags = document.getElementById(`hc-tags-${i}`);
          if (d.status && tags) tags.insertAdjacentHTML("beforeend", `<span class="pill">${esc(d.status)}</span>`);
          const bg = document.getElementById(`hc-bg-${i}`);
          if (d.banner && d.banner !== it.capa && bg) {
            bg.classList.add("sharp");
            bg.style.backgroundImage = `url('${proxyUrl(d.banner, refFor(it.fonte))}')`;
          }
        });
      });
      heroStart();
    }

    function heroGo(n) {
      const total = hero.items.length;
      if (!total) return;
      hero.idx = (n + total) % total;
      document.querySelectorAll("#hero-carousel .hc-slide").forEach((s, i) => s.classList.toggle("active", i === hero.idx));
      document.querySelectorAll("#hero-carousel .hc-dot").forEach((d, i) => d.classList.toggle("active", i === hero.idx));
    }

    function heroPause(p) { hero.paused = p; }

    function heroStart() {
      clearInterval(hero.timer);
      hero.timer = setInterval(() => {
        const home = document.getElementById("tab-home");
        if (!hero.paused && home && !home.classList.contains("hidden")) heroGo(hero.idx + 1);
      }, 7000);
    }

    function discoverCardHtml(it) {
      const cover = it.capa ? proxyUrl(it.capa, refFor(it.fonte)) : "";
      return `
        <div class="dcard" data-url="${esc(it.url)}" onclick='openManga(${JSON.stringify(it.url)}, ${JSON.stringify(it.fonte)}, "home")'>
          ${cover ? `<div class="dcard-bg" style="background-image:url('${cover}')"></div>` : ""}
          ${cover ? `<img class="dcard-cover" src="${cover}" alt="${esc(it.titulo)}" loading="lazy" onerror="this.style.visibility='hidden'" />` : `<div class="dcard-cover dcard-nocover">Sem capa</div>`}
          <div class="dcard-info">
            <div class="dcard-title">${esc(it.titulo)}</div>
            <div class="dcard-tags">${tagsHtml(it)}</div>
            <div class="dcard-desc loading">Carregando descrição...</div>
            <div class="dcard-foot"><span class="btn btn-sm">Explorar →</span></div>
          </div>
        </div>`;
    }

    async function appendHomeFeedItems(items, gen) {
      const grid = document.getElementById("discover-grid");
      for (const it of items) {
        grid.insertAdjacentHTML("beforeend", discoverCardHtml(it));
        feed.cardsRendered++;
        if (feed.cardsRendered % 3 === 0) {
          const anime = await nextHomeAnime(gen);
          if (gen !== feed.gen) return;
          if (anime) grid.insertAdjacentHTML("beforeend", homeAnimeCardHtml(anime));
        }
        if (feed.cardsRendered % 8 === 0) {
          const launch = await nextHomeLaunch(gen);
          if (gen !== feed.gen) return;
          if (launch) {
            homeFeedItems[launch.url] = launch;
            grid.insertAdjacentHTML("beforeend", homeLaunchCardHtml(launch));
          }
        }
      }
      grid.querySelectorAll(".dcard:not([data-obs])").forEach(card => {
        card.dataset.obs = "1";
        briefObserver.observe(card);
      });
    }

    const briefObserver = new IntersectionObserver(entries => {
      entries.forEach(ent => {
        if (!ent.isIntersecting) return;
        const card = ent.target;
        briefObserver.unobserve(card);
        const it = card.closest("#discover-grid")
          ? homeFeedItems[card.dataset.url]
          : feedItems[card.dataset.url];
        if (!it) return;
        fetchBrief(it).then(d => {
          const desc = card.querySelector(".dcard-desc");
          if (!desc) return;
          desc.classList.remove("loading");
          desc.textContent = (d && d.sinopse) || "Sem descrição disponível.";
          const tags = card.querySelector(".dcard-tags");
          if (d && d.status && tags) tags.insertAdjacentHTML("beforeend", `<span class="pill">${esc(d.status)}</span>`);
        });
      });
    }, { rootMargin: "200px" });

    async function loadDiscoverPage() {
      if (feed.loading || feed.done) return;
      if (!navigator.onLine) {
        renderErrorPanel("feed-status", new Error("Offline"), {
          kind: "offline",
          title: "Destaques indisponíveis offline",
          message: "Você ainda pode acessar sua Biblioteca e os capítulos salvos neste dispositivo.",
          compact: true,
          retryLabel: "Tentar novamente",
          retry: () => loadDiscoverPage()
        });
        document.getElementById("hero-carousel").classList.add("hidden");
        return;
      }
      if (feed.page >= RECOMMENDATION_PAGES_PER_CYCLE) {
        reloadDiscover(true);
        return;
      }
      feed.loading = true;
      feed.error = false;
      const gen = feed.gen;
      const status = document.getElementById("feed-status");
      status.textContent = "Carregando mais obras...";
      try {
        const next = feed.pageOffset + feed.page + 1;
        const res = await fetch(`/api/discover?page=${next}`);
        if (!res.ok) throw new Error("HTTP " + res.status);
        const data = await res.json();
        if (gen !== feed.gen) return;
        feed.page = next;
        let novos = shuffleItems((data.items || []).filter(it => !feed.seen.has(it.url)));
        if (!novos.length) {
          if (feed.seen.size) {
            reloadDiscover(true);
            return;
          }
          feed.done = true;
          status.textContent = feed.seen.size ? "Você chegou ao fim da lista." : "Nenhuma obra encontrada no momento.";
          if (!hero.items.length) document.getElementById("hero-carousel").classList.add("hidden");
          return;
        }
        novos.forEach(it => { feed.seen.add(it.url); homeFeedItems[it.url] = it; });
        if (!hero.items.length) {
          const mangaSlides = novos.slice(0, 3);
          const animeSlides = [];
          for (let i = 0; i < 2; i++) {
            const anime = await nextHomeAnime(gen);
            if (gen !== feed.gen) return;
            if (anime) {
              animeSlides.push({
                ...anime,
                kind: "anime",
                titulo: anime.title,
                capa: anime.cover || anime.banner || ""
              });
            }
          }
          buildHero(shuffleItems([...mangaSlides, ...animeSlides]));
          novos = novos.slice(mangaSlides.length);
        }
        await appendHomeFeedItems(novos, gen);
        if (gen !== feed.gen) return;
        status.textContent = "";
      } catch (err) {
        if (gen !== feed.gen) return;
        feed.error = true;
        if (!hero.items.length) document.getElementById("hero-carousel").classList.add("hidden");
        renderErrorPanel(status, err, {
          title: "Não foi possível carregar as obras",
          message: "Os destaques precisam de conexão; sua Biblioteca e os capítulos salvos continuam acessíveis.",
          compact: true,
          retryLabel: "Tentar novamente",
          retry: () => loadDiscoverPage()
        });
      } finally {
        if (gen !== feed.gen) return;
        feed.loading = false;
        // reinicia a observação: se o final da página ainda estiver visível, carrega a próxima página
        if (feed.observer && !feed.done && !feed.error) {
          const s = document.getElementById("feed-sentinel");
          feed.observer.unobserve(s);
          feed.observer.observe(s);
        }
      }
    }

    function initDiscover() {
      if (feed.started) return;
      if (!navigator.onLine) return;
      feed.started = true;
      feed.observer = new IntersectionObserver(entries => {
        if (entries.some(e => e.isIntersecting)) loadDiscoverPage();
      }, { rootMargin: "600px" });
      feed.observer.observe(document.getElementById("feed-sentinel"));
    }

    function reloadDiscover(scrollToTop = false) {
      feed.gen++;
      feed.pageOffset = nextRecommendationOffset(feed.pageOffset);
      feed.page = 0; feed.done = false; feed.error = false; feed.loading = false;
      feed.seen = new Set();
      feed.cardsRendered = 0;
      homeLaunchFeed.requestId++;
      homeLaunchFeed.pageOffset = nextRecommendationOffset(homeLaunchFeed.pageOffset);
      homeLaunchFeed.page = 0;
      homeLaunchFeed.items = [];
      homeLaunchFeed.next = 0;
      homeLaunchFeed.seen = new Set();
      homeLaunchFeed.loading = false;
      homeLaunchFeed.done = false;
      homeAnimeFeed.requestId++;
      homeAnimeFeed.pageOffset = nextRecommendationOffset(homeAnimeFeed.pageOffset);
      homeAnimeFeed.page = 0;
      homeAnimeFeed.items = [];
      homeAnimeFeed.next = 0;
      homeAnimeFeed.seen = new Set();
      homeAnimeFeed.loading = false;
      homeAnimeFeed.done = false;
      clearInterval(hero.timer);
      hero.items = [];
      const grid = document.getElementById("discover-grid");
      grid.querySelectorAll(".dcard[data-obs]").forEach(card => briefObserver.unobserve(card));
      Object.keys(homeFeedItems).forEach(url => delete homeFeedItems[url]);
      grid.innerHTML = "";
      document.getElementById("feed-status").textContent = "";
      const box = document.getElementById("hero-carousel");
      box.classList.remove("hidden");
      box.innerHTML = `<div class="hc-skeleton">Carregando destaques...</div>`;
      if (scrollToTop) box.scrollIntoView({ behavior: "smooth", block: "start" });
      loadDiscoverPage();
    }

    function registerPwaServiceWorker() {
      if (!navigator.onLine) return;
      if (!("serviceWorker" in navigator)) {
        showToast("Este navegador não oferece suporte ao modo PWA offline.");
        return;
      }
      const pageUrl = new URL(window.location.href);
      if (!pageUrl.pathname.endsWith("/") && !/\.[^/]+$/.test(pageUrl.pathname)) {
        pageUrl.pathname += "/";
      }
      const appBaseUrl = new URL("./", pageUrl);
      navigator.serviceWorker.register(new URL("service-worker.js?v=4", appBaseUrl), { scope: appBaseUrl.pathname }).catch(error => {
        console.error("Falha ao registrar o service worker do Syndra.", error);
        const host = document.getElementById("global-error-host");
        host.classList.remove("hidden");
        renderErrorPanel(host, error, {
          title: "O modo offline não pôde ser preparado",
          message: "O app continua disponível online, mas ainda não foi salvo para uso offline.",
          compact: true,
          dismissible: true
        });
      });
    }

    registerPwaServiceWorker();
    updateApiResourceUrls();
    if (apiBaseLoadError) setApiStatus("offline", apiBaseLoadError);
    else checkApiConnection();
    setInterval(() => {
      if (!document.hidden) checkApiConnection();
    }, 60000);
    window.addEventListener("unhandledrejection", event => {
      const error = event.reason instanceof Error ? event.reason : new Error(String(event.reason || "Falha inesperada."));
      const host = document.getElementById("global-error-host");
      host.classList.remove("hidden");
      renderErrorPanel(host, error, {
        title: "Uma ação não pôde ser concluída",
        message: "O Syndra encontrou um problema inesperado. Tente recarregar ou consulte os detalhes técnicos.",
        compact: true,
        dismissible: true,
        retryLabel: "Recarregar",
        retry: () => window.location.reload()
      });
    });
    setInterval(refreshTasks, 2000);
    refreshTasks();
    loadLibrary();
    initTheme();
    initSupportPrompt();
    goHome();
    openSharedMangaFromLocation();
    if (navigator.onLine) {
      initDiscover();
      loadDiscoverPage();
    } else {
      renderErrorPanel("feed-status", new Error("Offline"), {
        kind: "offline",
        title: "Destaques indisponíveis offline",
        message: "Você ainda pode acessar sua Biblioteca e os capítulos salvos neste dispositivo.",
        compact: true
      });
      document.getElementById("hero-carousel").classList.add("hidden");
    }
    window.addEventListener("online", () => {
      apiRetryDelay = 5000;
      if (apiRetryTimer) {
        clearTimeout(apiRetryTimer);
        apiRetryTimer = null;
      }
      checkApiConnection();
      registerPwaServiceWorker();
      updateApiResourceUrls();
      loadLibrary();
      initDiscover();
      loadDiscoverPage();
    });
    window.addEventListener("offline", () => {
      if (apiRetryTimer) {
        clearTimeout(apiRetryTimer);
        apiRetryTimer = null;
      }
      apiHealthRequestId++;
      if (apiHealthController) apiHealthController.abort();
      apiHealthController = null;
      apiHealthRequest = null;
      setApiStatus("offline", "Offline — sem conexão com a internet.");
      updateApiResourceUrls();
      loadLibrary();
      if (chapterReader.offlinePath) renderReaderPage();
      renderErrorPanel("feed-status", new Error("Offline"), {
        kind: "offline",
        title: "Você está sem conexão",
        message: "A pesquisa e os destaques não podem atualizar, mas a Biblioteca e os capítulos salvos continuam acessíveis.",
        compact: true,
        retryLabel: "Verificar conexão",
        retry: () => loadDiscoverPage()
      });
      document.getElementById("hero-carousel").classList.add("hidden");
    });
  </script>
</body>
</html>
"""

@app.get("/", response_class=HTMLResponse)
def index():
    return HTMLResponse(content=HTML_PAGE)

# =============================================================================
# 8. INICIALIZAÇÃO DO SERVIDOR
# =============================================================================
def abrir_navegador(url: str):
    time.sleep(1.2)
    try: webbrowser.open(url)
    except Exception: pass

def main():
    host, port = "127.0.0.1", 2237
    url = f"http://{host}:{port}"
    print(Fore.CYAN + Style.BRIGHT + "\n" + "=" * 60)
    print(Fore.CYAN + Style.BRIGHT + "   SYNDRA • MULTI-SOURCE READER")
    print(Fore.GREEN + f"   Servidor rodando em: {url}")
    print(Fore.YELLOW + f"   Downloads salvos em: {DOWNLOAD_DIR}")
    print(Fore.BLACK + Style.BRIGHT + "=" * 60 + "\n")
    threading.Thread(target=abrir_navegador, args=(url,), daemon=True).start()
    uvicorn.run(app, host=host, port=port, log_level="warning", ws="none")

if __name__ == "__main__":
    main()