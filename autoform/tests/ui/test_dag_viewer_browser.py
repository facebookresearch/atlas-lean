from __future__ import annotations

import html
import json
import os
import re
from collections.abc import Iterator
from contextlib import contextmanager
from dataclasses import dataclass
from pathlib import Path
from urllib.parse import quote, unquote, urljoin, urlsplit

import html5lib
import pytest

from autoform_cli.scaffold import scaffold_project
from autoform_cli.ui import dag_viewer, project_map, site_index
from autoform_cli.ui.render import render_site
from tests.facts_fixture import write_annotated
from tests.ui.browser_support import REQUIRED as _REQUIRED, served as _served, webkit
from tests.ui.test_graph_view_rendering import _MARK_FLOORS
from tests.ui.test_integrated_publication import _decoded_relations

_TITLE_MATH_SCOPE = r"Groups $\ZZ/n$ and code `$literal$`"
_TITLE_MATH_FOUNDATION = r"Groups $\mathbb{Z}/n$ and code `$literal$`"
if _REQUIRED:
    import playwright.sync_api as playwright
else:
    playwright = pytest.importorskip(
        "playwright.sync_api",
        reason="the optional browser extra is required for WebKit regression tests",
    )


@pytest.fixture(scope="module")
def webkit_browser() -> Iterator[object]:
    with webkit() as browser:
        yield browser


# WebKit reports this when a resize callback changes layout again within one frame. It is a
# notice, not an uncaught exception, and it failed unrelated tests at random; a real layout
# loop still fails the geometry assertions.
_BENIGN_PAGE_ERRORS = ("ResizeObserver loop completed with undelivered notifications.",)


@contextmanager
def _page(browser: object, **options: object) -> Iterator[object]:
    """Open a page in a context of its own, close it, and fail on any uncaught page error."""
    context = browser.new_context(**options)
    errors: list[str] = []
    page = context.new_page()
    page.on("pageerror", lambda error: errors.append(str(error)))
    try:
        yield page
    finally:
        context.close()
    assert [error for error in errors if error not in _BENIGN_PAGE_ERRORS] == []


@pytest.fixture()
def desktop_page(webkit_browser: object) -> Iterator[object]:
    with _page(webkit_browser, viewport={"width": 1280, "height": 900}) as page:
        yield page


@pytest.fixture()
def mobile_page(webkit_browser: object) -> Iterator[object]:
    # Reduced motion keeps the sheet from sliding while a test measures it.
    with _page(
        webkit_browser,
        viewport={"width": 390, "height": 844},
        is_mobile=True,
        has_touch=True,
        reduced_motion="reduce",
    ) as page:
        yield page


@dataclass(frozen=True)
class _ExplorerConsumer:
    """Canonical routes, scope payloads and typed relations captured from the actual publisher."""

    url: str
    records: dict[str, dict]
    graphs: dict[str, dict]
    headings: dict[str, str]
    page_titles: dict[str, str]
    relations: list[list[object]]

    def route(self, node_id: str) -> str:
        return urljoin(self.url + "/dependencies/index.json", self.records[node_id]["route"])

    def heading(self, node_id: str) -> str:
        return self.headings[urlsplit(self.route(node_id)).path]

    def title(self, node_id: str) -> str:
        record = self.records[node_id]
        return record["title"] if record.get("result") else self.page_titles[urlsplit(self.route(node_id)).path]


def _write_consumer(path: Path, content: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    write_annotated(path, content)


def _consumer_article(roadmap: Path, node_id: str, title: str, *, depends: str = "",
                      claim: str = "not_ready: true\n", declaration: str = "theorem", text: str = "") -> None:
    _write_consumer(roadmap / (node_id + ".md"), (
        "---\ndeclaration: " + declaration + "\n" + claim + "---\n\n# " + title + "\n\n"
        + (text or "This authored synthetic statement retains the identity $0=0$ in its complete reading page.")
        + "\n\n## Depends on\n\n" + (depends or "No prerequisites.") + "\n"
    ))


@pytest.fixture(scope="module")
def explorer_consumer(tmp_path_factory: pytest.TempPathFactory) -> Iterator[_ExplorerConsumer]:
    """Render real authored stress cases; no manual graph, status, layout or reading reconstruction.

    Lean source below is inspected by the publisher, not built by a proof kernel.
    The chapter has 63 leaves, global search has 60 matching auxiliary results,
    the large scope has 1,000 not-ready statements, and chain/star dependencies
    are authored between the statements of 33 actual child topics.
    """
    from mkdocs.commands.build import build
    from mkdocs.config import load_config

    project = tmp_path_factory.mktemp("explorer-consumer") / "project"
    scaffold_project(project, title="Explorer consumer")
    roadmap = project / "blueprint/roadmap"
    _write_consumer(project / "blueprint/README.md", (
        "# Explorer consumer\n\nComplete authored reading is available without JavaScript.\n\n"
        "- [Mathematical library](roadmap/README.md)\n"
    ))
    scopes = ("chapter", "remote", "chain", "star", "flat", "mixed", "atlas", "topics")
    _write_consumer(roadmap / "README.md", "# Mathematical library\n\n" + "".join(
        f"- [{scope.title()}]({scope}/README.md)\n" for scope in scopes
    ))
    _write_consumer(roadmap / "chapter/README.md", (
        "---\nnavigation: module\n---\n\n# Dependency chapter\n\n"
        "The complete chapter introduces the foundation, middle lemma and target theorem.\n\n"
        "- [Foundation](foundation.md)\n- [Middle lemma](middle.md)\n- [Target theorem](target.md)\n"
        + "".join(f"- [Auxiliary result {n}](auxiliary-{n:02d}.md)\n" for n in range(60))
    ))
    _consumer_article(roadmap, "chapter/foundation", "Foundation", declaration="def",
                      claim="statement: formalized\nlean: ExplorerFixture.foundation\n")
    _consumer_article(roadmap, "chapter/middle", "Middle lemma", declaration="lemma",
                      claim="statement: formalized\nlean: ExplorerFixture.middle\n",
                      depends="- [Foundation](foundation.md)")
    _consumer_article(roadmap, "chapter/target", "Target theorem", depends="- [Middle lemma](middle.md)", text=(
        "The target theorem gathers the foundation and the middle lemma into one statement: $0=0$.\n\n"
        + "\n\n".join(f"Explanation {n}. " + "This complete mathematical paragraph remains in the reading page. " * 4
                     for n in range(6))
        + "\n\nFinal sentence of the complete target statement."
    ))
    for n in range(60):
        _consumer_article(roadmap, f"chapter/auxiliary-{n:02d}", f"Auxiliary result {n}", declaration="lemma")
    _write_consumer(roadmap / "remote/README.md", (
        "---\nnavigation: module\n---\n\n# Remote scope\n\n- [Remote theorem](deep-theorem.md)\n"
        "- [Operators on $L^2$](operators.md)\n- [Order](order.md)\n"
    ))
    _consumer_article(roadmap, "remote/deep-theorem", "Remote theorem",
                      claim="statement: formalized\nlean: Remote.Namespace.deepTheorem\n",
                      text="A spectral gap statement for the remote synthetic fixture retains the identity $0=0$.")
    # Titles whose reading labels hold a formula, and &, < and quotes.
    _consumer_article(roadmap, "remote/operators", "Operators on $L^2$")
    _consumer_article(roadmap, "remote/order", 'A < B & "C"')

    for shape in ("chain", "star"):
        _write_consumer(roadmap / f"{shape}/README.md", (
            f"---\nnavigation: module\n---\n\n# Connected {shape}\n\n"
            + "".join(f"- [Dense chapter {n}](chapter-{n:02d}/README.md)\n" for n in range(33))
        ))
        for n in range(33):
            _write_consumer(roadmap / f"{shape}/chapter-{n:02d}/README.md", (
                f"---\nnavigation: module\n---\n\n# Dense chapter {n}\n\n"
                "This authored topic retains its complete statement.\n\n- [Identity](result.md)\n"
            ))
            previous = n - 1 if shape == "chain" else 0
            depends = f"- [Earlier identity](../chapter-{previous:02d}/result.md)" if n else ""
            _consumer_article(roadmap, f"{shape}/chapter-{n:02d}/result", f"{shape.title()} identity {n}", depends=depends)

    _write_consumer(roadmap / "flat/README.md", (
        "---\nnavigation: module\n---\n\n# Flat scope\n\n"
        "Every item below is an authored not-ready statement, not an invented payload entry.\n\n"
        + "".join(f"- [Flat item {n}](item-{n:04d}.md)\n" for n in range(1_000))
    ))
    for n in range(1_000):
        _consumer_article(roadmap, f"flat/item-{n:04d}", f"Flat item {n}")

    mixed = ("a", "b", "isolate-1", "isolate-2")
    _write_consumer(roadmap / "mixed/README.md", (
        "---\nnavigation: module\n---\n\n# Mixed scope\n\n"
        + "".join(f"- [Mixed {name}]({name}.md)\n" for name in mixed)
    ))
    for name in mixed:
        _consumer_article(roadmap, f"mixed/{name}", f"Mixed {name}", depends="- [Mixed a](a.md)" if name == "b" else "")

    areas = ("Algebra", "Analysis & Probability", "Discrete Mathematics & Computation",
             "Foundations & Logic", "Geometry & Topology")
    atlas_topics = [("topology", "Topology", areas[-1], 80), ("algebra", "Algebra", areas[0], 40),
                    ("analysis", "Analysis", areas[1], 20)]
    atlas_topics += [(f"auxiliary-{n:02d}", f"Auxiliary topic {n}", areas[n % len(areas)], 1) for n in range(26)]
    _write_consumer(roadmap / "atlas/README.md", (
        "---\nnavigation: module\n---\n\n# Knowledge atlas\n\n"
        "The regions below come from these authored areas, not from file paths.\n\n"
        + "".join(f"- [{title}]({name}/README.md)\n" for name, title, _area, _count in atlas_topics)
        + "- [Library inventory](library/README.md)\n"
    ))
    for name, title, area, count in atlas_topics:
        _write_consumer(roadmap / f"atlas/{name}/README.md", (
            f"---\nnavigation: module\narea: {area}\n---\n\n# {title}\n\n"
            + ("Topology studies continuity, deformation, and invariants preserved by continuous maps.\n\n" if name == "topology" else "")
            + "".join(f"- [Identity {n}](item-{n:02d}.md)\n" for n in range(count))
        ))
        for n in range(count):
            if name == "algebra" or name == "topology" and n < 60:
                claim = "statement: formalized\nproof: formalized\nlean: ExplorerFixture.zero_identity\n"
            elif name == "analysis" or name == "topology":
                claim = "statement: formalized\nlean: ExplorerFixture.zero_identity\n"
            else:
                claim = "not_ready: true\n"
            depends = ""
            if name == "topology" and n == 0:
                depends = "- [Algebra identity](../algebra/item-00.md)\n- [Analysis identity](../analysis/item-00.md)"
            _consumer_article(roadmap, f"atlas/{name}/item-{n:02d}", f"{title} identity {n}", claim=claim, depends=depends)
    _write_consumer(roadmap / "atlas/library/README.md", (
        "---\nnavigation: source\narea: Algebra\n---\n\n# Library inventory\n\n"
        "- [Inspected module](module.md)\n"
    ))
    _write_consumer(roadmap / "atlas/library/module.md", (
        "---\ncatalog: module\n---\n\n# Inspected module\n\n"
        "This module inventory is not a mathematical proof.\n"
    ))

    _write_consumer(roadmap / "topics/README.md", (
        "---\nnavigation: module\n---\n\n# Topics and results\n\n"
        "- [Compactness](compactness/README.md)\n- [Heine-Borel theorem](heine-borel.md)\n"
        "- [Tychonoff theorem](tychonoff.md)\n- [Topology library](library.md)\n"
    ))
    _write_consumer(roadmap / "topics/compactness/README.md", (
        "---\nnavigation: module\n---\n\n# Compactness\n\n- [Identity](identity.md)\n"
    ))
    _consumer_article(roadmap, "topics/compactness/identity", "Compactness identity")
    for name, title in (("heine-borel", "Heine-Borel theorem"), ("tychonoff", "Tychonoff theorem")):
        _consumer_article(roadmap, f"topics/{name}", title)
    names = ["Topology.«open, closed»", *(f"Topology.lemma{n}" for n in range(2, 11))]
    _write_consumer(roadmap / "topics/library.md", (
        "---\ncatalog: module\nlean: " + ", ".join(names) + "\n---\n\n# Topology library\n\n"
        "All ten names are retained in the full authored inventory:\n\n"
        + "\n".join(f"- \x60{name}\x60" for name in names) + "\n"
    ))
    _write_consumer(project / "ExplorerFixture.lean", (
        "namespace ExplorerFixture\ndef foundation : Nat := 0\n"
        "theorem middle : (0 : Nat) = 0 := rfl\n"
        "theorem zero_identity : (0 : Nat) = 0 := rfl\nend ExplorerFixture\n"
        "namespace Remote.Namespace\ntheorem deepTheorem : (0 : Nat) = 0 := by sorry\nend Remote.Namespace\n"
        "namespace Topology\ndef «open, closed» : Nat := 0\n"
        + "".join(f"theorem lemma{n} : (0 : Nat) = 0 := rfl\n" for n in range(2, 11)) + "end Topology\n"
    ))
    render_site(project / "blueprint", project / "site-src", lean_root=project)
    build(load_config(config_file=str(project / "mkdocs.yml"), strict=True))
    index_path = project / "site/dependencies/index.json"
    index = json.loads(index_path.read_text(encoding="utf-8"))
    records = {node["id"]: node for node in index["nodes"]}
    graphs = {
        scope: json.loads((index_path.parent / unquote(urlsplit(records[scope]["data_url"]).path)).read_text(encoding="utf-8"))
        for scope in scopes
    }
    headings, page_titles = {}, {}
    for record in records.values():
        path = urlsplit(urljoin("https://fixture.invalid/dependencies/index.json", record["route"])).path
        if path in headings:
            continue
        document = html5lib.parse((project / "site" / unquote(path.lstrip("/"))).read_text(encoding="utf-8"),
                                 namespaceHTMLElements=False)
        source = next(node for node in document.iter("div") if "bp-reading-source" in node.get("class", "").split())
        heading = next(source.iter("h1"), None)
        assert source.get("data-page-title") or heading is not None, "Published reading needs its own heading or title metadata"
        page_titles[path] = source.get("data-page-title") or "".join(heading.itertext()).strip()
        headings[path] = "".join(heading.itertext()).strip() if heading is not None else page_titles[path]
    assert len(graphs["chapter"]["nodes"]) == 63
    assert len(graphs["flat"]["nodes"]) == 1_000
    assert [records[f"chapter/{name}"]["status"] for name in ("foundation", "middle", "target")] == [
        "fully_proved", "can_prove", "not_ready",
    ]
    assert sum(node["title"].startswith("Auxiliary result ") for node in records.values()) == 60
    assert all(records[node_id]["result"] for node_id in ("chapter/target", "remote/deep-theorem", "flat/item-0150"))

    # A deliberately unsupported bare host is static only. Its links point to
    # the same real publisher output; it must never launch a second renderer.
    fallback = dag_viewer.render_container(
        urljoin("/dependencies/index.json", records["roadmap"]["data_url"]), script_href="javascripts/blueprint-dag.js",
        style_href="stylesheets/blueprint-dag.css",
        fallback_links=tuple((records[f"chapter/{name}"]["title"], urljoin("/dependencies/index.json", records[f"chapter/{name}"]["route"]))
                             for name in ("foundation", "middle", "target")),
    )
    _write_consumer(project / "site/bare.html", "<!doctype html><title>Linked fallback</title><main>" + fallback + "</main>")
    with _served(project / "site") as url:
        yield _ExplorerConsumer(url, records, graphs, headings, page_titles, _decoded_relations(index))


@pytest.fixture(scope="module")
def empty_consumer_url(tmp_path_factory: pytest.TempPathFactory) -> Iterator[str]:
    from mkdocs.commands.build import build
    from mkdocs.config import load_config

    project = tmp_path_factory.mktemp("empty-explorer-consumer") / "project"
    scaffold_project(project, title="Fresh roadmap")
    _write_consumer(project / "blueprint/roadmap/README.md", "# Fresh roadmap\n\nNo mathematical articles are authored yet.\n")
    render_site(project / "blueprint", project / "site-src")
    build(load_config(config_file=str(project / "mkdocs.yml"), strict=True))
    with _served(project / "site") as url:
        yield url


@pytest.fixture(scope="module")
def overview_consumer_url(tmp_path_factory: pytest.TempPathFactory) -> Iterator[str]:
    """A roadmap whose page only lists its two child topics under a heading, so render marks it an overview."""
    from mkdocs.commands.build import build
    from mkdocs.config import load_config

    project = tmp_path_factory.mktemp("overview-consumer") / "project"
    scaffold_project(project, title="Overview consumer")
    roadmap = project / "blueprint/roadmap"
    _write_consumer(roadmap / "README.md", (
        "# Overview roadmap\n\n## Parts\n\n- [Algebra](algebra/README.md)\n- [Topology](topology/README.md)\n"
    ))
    for name in ("algebra", "topology"):
        _write_consumer(roadmap / name / "README.md", f"# {name.title()}\n\nOne result.\n\n- [Result](result.md)\n")
        _consumer_article(roadmap, f"{name}/result", f"{name.title()} result")
    render_site(project / "blueprint", project / "site-src")
    build(load_config(config_file=str(project / "mkdocs.yml"), strict=True))
    with _served(project / "site") as url:
        yield url


@pytest.fixture(scope="module")
def indexed_consumer_url(tmp_path_factory: pytest.TempPathFactory) -> Iterator[str]:
    """A roadmap whose page lists its two child topics under a heading of its own, between two paragraphs, the first
    with a <, so render writes the page as HTML for MkDocs."""
    from mkdocs.commands.build import build
    from mkdocs.config import load_config

    project = tmp_path_factory.mktemp("indexed-consumer") / "project"
    scaffold_project(project, title="Indexed consumer")
    roadmap = project / "blueprint/roadmap"
    _write_consumer(roadmap / "README.md", (
        "# Indexed roadmap\n\nThe opening paragraph, from <https://example.org/>.\n\n## Topics\n\n"
        "- [Algebra](algebra/README.md)\n"
        "- [Topology](topology/README.md)\n\n## Notes\n\nThe closing paragraph.\n"
    ))
    for name in ("algebra", "topology"):
        _write_consumer(roadmap / name / "README.md", f"# {name.title()}\n\nOne result.\n\n- [Result](result.md)\n")
        _consumer_article(roadmap, f"{name}/result", f"{name.title()} result")
    render_site(project / "blueprint", project / "site-src")
    build(load_config(config_file=str(project / "mkdocs.yml"), strict=True))
    with _served(project / "site") as url:
        yield url


@pytest.fixture(scope="module")
def readmeless_consumer_url(tmp_path_factory: pytest.TempPathFactory) -> Iterator[str]:
    """A roadmap without its README, so render writes the roadmap's page, which holds a statement; and a topic whose
    statement's card has a section of its own, beside a note with a section."""
    from mkdocs.commands.build import build
    from mkdocs.config import load_config

    project = tmp_path_factory.mktemp("readmeless-consumer") / "project"
    scaffold_project(project, title="Readmeless consumer")
    roadmap = project / "blueprint/roadmap"
    (roadmap / "README.md").unlink()
    _consumer_article(roadmap, "top", "Top theorem")
    _write_consumer(roadmap / "algebra/README.md", (
        "# Algebra\n\n## Overview\n\nThe topic's own section.\n\n- [Main theorem](main.md)\n- [A note](note.md)\n"
    ))
    _consumer_article(roadmap, "algebra/main", "Main theorem",
                      text="The main statement retains the identity $0=0$.\n\n## Remarks\n\nA remark on the main theorem.")
    _write_consumer(roadmap / "algebra/note.md", "# A note\n\n## Background\n\nWhat the topic rests on.\n")
    render_site(project / "blueprint", project / "site-src")
    build(load_config(config_file=str(project / "mkdocs.yml"), strict=True))
    with _served(project / "site") as url:
        yield url


@pytest.fixture(scope="module")
def site_url(request: pytest.FixtureRequest, tmp_path_factory: pytest.TempPathFactory) -> Iterator[str]:
    """Serve a blueprint as render and MkDocs publish it, under Material's styles and scripts.

    A test can pass a project setting for the roadmap's README, such as ``tracks_lean: false``.
    """
    from mkdocs.commands.build import build
    from mkdocs.config import load_config

    project = tmp_path_factory.mktemp("site") / "project"
    scaffold_project(project, title="Explorer fixture")
    roadmap = project / "blueprint/roadmap"
    setting = getattr(request, "param", None)
    (roadmap / "README.md").write_text(
        (f"---\n{setting}\n---\n\n" if setting else "")
        + "# Fixture roadmap\n\n- [Algebra](algebra/README.md)\n- [Topology](topology/README.md)\n",
        encoding="utf-8",
    )
    for chapter in ("Algebra", "Topology"):
        folder = roadmap / chapter.lower()
        folder.mkdir()
        (folder / "README.md").write_text(
            f"# {chapter}\n\n- [Base](base.md)\n- [Result](result.md)\n",
            encoding="utf-8",
        )
        write_annotated(
            folder / "base.md",
            "---\ndeclaration: def\n---\n\n# Base\n\nThe base object.\n\n## Depends on\n\nNo prerequisites.\n",
        )
        write_annotated(
            folder / "result.md",
            "---\ndeclaration: theorem\n---\n\n# Result\n\nThe main result.\n\n## Depends on\n\n- [Base](base.md)\n",
        )
    render_site(project / "blueprint", project / "site-src")
    build(load_config(config_file=str(project / "mkdocs.yml")))
    with _served(project / "site") as url:
        yield url


def _offline(page: object, site_url: str) -> object:
    """Keep a built site's CDN scripts and web fonts off the network."""
    page.route(lambda url: not url.startswith(site_url), lambda route: route.abort())
    return page


def _open_site(page: object, site_url: str, path: str) -> object:
    """Open a real published consumer, including legacy aliases, after its full reader mounts."""
    _offline(page, site_url)
    page.goto(f"{site_url}/{path}")
    _ready_site(page)
    return page


def _ready_site(page: object) -> None:
    page.locator(".bp-dag-integrated .bp-whole-map .pm-app").wait_for()
    playwright.expect(page.locator(".bp-reading-body > .bp-reading-source")).to_have_count(1)
    playwright.expect(page.locator(".bp-explorer-page > .bp-reading-source")).to_have_count(0)


def _site_record(page: object, site_url: str, node_id: str) -> dict[str, object]:
    response = page.request.get(f"{site_url}/dependencies/index.json", timeout=10_000)
    assert response.ok
    return next(node for node in response.json()["nodes"] if node["id"] == node_id)


def _site_route(page: object, site_url: str, node_id: str) -> str:
    record = _site_record(page, site_url, node_id)
    assert isinstance(record["route"], str)
    route = urljoin(f"{site_url}/dependencies/index.json", record["route"])
    assert route.startswith(site_url + "/wiki/"), "The reader permalink must be a canonical book page"
    return route


def _reading_card(page: object, node_id: str) -> object:
    card = page.locator(f'.bp-reading-body .bp-thmwrapper[data-autoform-node-id="{node_id}"]')
    playwright.expect(card).to_have_count(1)
    return card


def _assert_hit(page: object, control: object) -> None:
    playwright.expect(control).to_be_visible()
    assert control.evaluate(
        """element => {
          const box = element.getBoundingClientRect();
          const x = Math.max(0, box.left) + Math.min(box.width, innerWidth - Math.max(0, box.left)) / 2;
          const y = Math.max(0, box.top) + Math.min(box.height, innerHeight - Math.max(0, box.top)) / 2;
          const hit = document.elementFromPoint(x, y);
          return hit === element || element.contains(hit);
        }"""
    )


def _rgba(colour: str) -> list[float]:
    """A colour's sRGB channels and alpha, from 0 to 1: a palette's hex, or a computed colour, which WebKit writes as
    rgb() or rgba() when plain and as color(srgb) when mixed."""
    if colour.startswith("#"):
        return [int(colour[index : index + 2], 16) / 255 for index in (1, 3, 5)] + [1.0]
    numbers = [float(part) for part in re.findall(r"[\d.]+", colour.removeprefix("color(srgb "))]
    scale = 1 if colour.startswith("color(") else 255
    return [number / scale for number in numbers[:3]] + [numbers[3] if len(numbers) > 3 else 1.0]


def _contrast(first: str, second: str) -> float:
    def luminance(colour: str) -> float:
        linear = [c / 12.92 if c <= 0.04045 else ((c + 0.055) / 1.055) ** 2.4 for c in _rgba(colour)[:3]]
        return 0.2126 * linear[0] + 0.7152 * linear[1] + 0.0722 * linear[2]

    high, low = sorted((luminance(first), luminance(second)), reverse=True)
    return (high + 0.05) / (low + 0.05)


def _backdrop(element: object) -> str:
    """The 8-bit colour the screen shows behind ``element``'s content: its background over each of its ancestors'."""
    layers = element.evaluate("""node => { const layers = [];
      for (let at = node; at; at = at.parentElement) layers.unshift(getComputedStyle(at).backgroundColor);
      return layers; }""")
    shown = [1.0, 1.0, 1.0]
    for layer in layers:
        *colour, alpha = _rgba(layer)
        shown = [alpha * top + (1 - alpha) * under for top, under in zip(colour, shown)]
    return "rgb(" + ", ".join(str(round(255 * channel)) for channel in shown) + ")"


def _ink(page: object, colour: str) -> str:
    """``colour``, such as one of the explorer's var()s or a system colour, as the explorer's page computes it."""
    return page.evaluate("""colour => { const probe = document.createElement('span'); probe.style.color = colour;
      document.querySelector('.bp-dag-viewer').append(probe); const ink = getComputedStyle(probe).color; probe.remove();
      return ink; }""", colour)


def _ring(control: object) -> list[object]:
    """Whether ``control`` shows keyboard focus, and the outline it draws."""
    return control.evaluate("""node => { const style = getComputedStyle(node);
      return [node.matches(':focus-visible'), style.outlineStyle, style.outlineWidth, style.outlineColor]; }""")


def _reference_counts(relations: list[list[object]], owner_id: str, target_id: str) -> tuple[int, int]:
    """Original weights in these one-direction fixtures, not a reciprocal-link resolver."""
    pair = {owner_id, target_id}
    assert len(pair) == 2
    edges = [relation for relation in relations if set(relation[:2]) == pair]
    assert len(edges) == 1, "This fixture reference must name one unambiguous original directed pair"
    counts = (edges[0][2], edges[0][3])
    assert all(type(count) is int and count >= 0 for count in counts) and sum(counts) > 0
    return counts


def _named_reference(disclosure: object, target: object, href: str, counts: tuple[int, int]) -> object:
    """Match a reference by the name its statement shows, and its exact typed descriptions."""
    playwright.expect(target).to_have_count(1)
    title = target.locator(".bp-thmheading > .bp-thmtitle").text_content()
    assert isinstance(title, str)
    label = title.strip()
    link = disclosure.locator("a.bp-ref").filter(has_text=re.compile(r"^" + re.escape(label) + r"$"))
    playwright.expect(link).to_have_count(1)
    playwright.expect(link).to_have_text(label)
    published_href = link.get_attribute("href")
    assert published_href is not None and urljoin(disclosure.page.url, published_href) == href
    weights = ", ".join(
        f"{count} {kind} {'dependency' if count == 1 else 'dependencies'}"
        for count, kind in zip(counts, ("statement", "proof")) if count
    )
    assert link.get_attribute("aria-label") is None
    playwright.expect(link).to_have_attribute("title", weights)
    playwright.expect(link).to_have_accessible_description(weights)
    playwright.expect(link).to_have_accessible_name(label)
    playwright.expect(link).to_be_visible()
    return link


def _open_dependency(card: object, consumer: _ExplorerConsumer, target_id: str) -> object:
    """Use the existing disclosure, canonical endpoint and original typed pair."""
    disclosure = card.locator("details.bp-dependencies")
    playwright.expect(disclosure).to_have_count(1)
    if disclosure.get_attribute("open") is None:
        disclosure.locator(":scope > summary").click()
    owner_id = card.get_attribute("data-autoform-node-id")
    assert owner_id in consumer.records and target_id in consumer.records
    target = card.page.locator(
        ".bp-reading-source .bp-thmwrapper[data-autoform-node-id=" + json.dumps(target_id) + "]"
    )
    playwright.expect(target.locator(".bp-thmheading > .bp-thmtitle")).to_have_text(
        consumer.records[target_id]["title"]
    )
    return _named_reference(
        disclosure, target, consumer.route(target_id), _reference_counts(consumer.relations, owner_id, target_id)
    )


def _close_phone_reading(page: object) -> None:
    """Reveal the map/list through the actual Reading handle, whose taps cycle half, full and the peek."""
    handle = page.locator(".bp-dag-sheet-handle")
    for _ in range(2):
        if handle.get_attribute("aria-expanded") != "true":
            break
        _assert_hit(page, handle)
        handle.click()
    playwright.expect(handle).to_have_attribute("aria-expanded", "false")
    playwright.expect(page.locator(".bp-dag-inspector-inner")).to_have_attribute("inert", "")
    _paint_frame(page)


@pytest.fixture(scope="module")
def marked_math_site_url(tmp_path_factory: pytest.TempPathFactory) -> Iterator[str]:
    """A genuine marked-math consumer with 55 authored dependents, not an inconsistent payload-only patch."""
    from mkdocs.commands.build import build
    from mkdocs.config import load_config

    project = tmp_path_factory.mktemp("marked-math-site") / "project"
    scaffold_project(project, title="Marked mathematics fixture")
    (project / "blueprint/tex-macros.json").write_text(
        json.dumps({"ZZ": r"\mathbb{Z}"}), encoding="utf-8",
    )
    roadmap = project / "blueprint/roadmap"
    (roadmap / "README.md").write_text(
        "# Mathematical library\n\n- [Algebra](algebra/README.md)\n- [Topology](topology/README.md)\n",
        encoding="utf-8",
    )
    expressions = (r"L\neq\{0\}", r"\overline{G}=C_n", r"D_n", r"n=1,2,3,4", r"6")
    for name in ("algebra", "topology"):
        folder = roadmap / name
        folder.mkdir()
        links = "- [Base](base.md)\n- [Result](result.md)\n"
        if name == "algebra":
            links += "- [Groups](title-foundation.md)\n- [Title-math target](title-target.md)\n- [Catalogue](catalog.md)\n"
        if name == "topology":
            links += "".join(f"- [Later {n}](later-{n}.md)\n" for n in range(55))
        heading = _TITLE_MATH_SCOPE if name == "algebra" else name.title()
        write_annotated(
            folder / "README.md",
            f"---\nnavigation: module\n---\n\n# {heading}\n\n{links}",
        )
        write_annotated(
            folder / "base.md",
            "---\ndeclaration: def\n---\n\n# Base\n\nThe base value is $0$. "
            "Navigate to [Result $y^2$](result.md).\n\n## Depends on\n\nNo prerequisites.\n",
        )
        notations = ", ".join("$" + expression + "$" for expression in expressions)
        write_annotated(
            folder / "result.md",
            "---\ndeclaration: theorem\n---\n\n# Result\n\n"
            + "The synthetic reading fixture retains these five mathematical notations: " + notations + ".\n\n"
            + "This complete explanatory paragraph stays in the mathematical reader. " * 10
            + "\n\nFinal sentence of the complete statement.\n\n## Depends on\n\n- [Base](base.md)\n",
        )
        if name == "algebra":
            write_annotated(
                folder / "title-foundation.md",
                "---\ndeclaration: def\n---\n\n# " + _TITLE_MATH_FOUNDATION
                + "\n\nThis authored group notation retains the identity $0=0$.\n\n"
                "## Depends on\n\nNo prerequisites.\n",
            )
            write_annotated(
                folder / "title-target.md",
                "---\ndeclaration: theorem\n---\n\n# Title-math target\n\n"
                "The actual [group notation](title-foundation.md) remains available in the reader.\n\n"
                "## Depends on\n\n- [Groups](title-foundation.md)\n",
            )
            _write_consumer(folder / "catalog.md", (
                "---\ncatalog: module\n---\n\n# Catalogue of groups\n\n"
                "An authored inventory is not a mathematical proof.\n\n"
                "## Sources\n\n- [Catalogue source](../../sources/catalog.md)\n"
            ))
            _write_consumer(project / "blueprint/sources/catalog.md", "# Catalogue source\n\nAuthored source commentary.\n")
        if name == "topology":
            for n in range(55):
                title = f"Later {n}" + (r" $\ZZ/n$ and `$literal$`" if n < 8 else "")
                write_annotated(
                    folder / f"later-{n}.md",
                    f"---\ndeclaration: theorem\n---\n\n# {title}\n\nThe identity $0=0$ is stated explicitly.\n\n"
                    "Its complete explanatory text remains available after relation navigation.\n\n"
                    "## Depends on\n\n- [Result](result.md)\n",
                )
    render_site(project / "blueprint", project / "site-src")
    build(load_config(config_file=str(project / "mkdocs.yml")))
    index = json.loads((project / "site/dependencies/index.json").read_text(encoding="utf-8"))
    assert sum(edge[0] == "topology/result" for edge in _decoded_relations(index)) == 55
    records = {node["id"]: node for node in index["nodes"]}
    for node_id, title in (("algebra", _TITLE_MATH_SCOPE), ("algebra/title-foundation", _TITLE_MATH_FOUNDATION)):
        assert records[node_id]["title"] == title
        assert records[node_id]["reading_title"] == site_index._reading_label(title)
    with _served(project / "site") as url:
        yield url


@pytest.fixture(scope="module")
def marked_math_runtime() -> object:
    from tests.ui.test_integrated_explorer_browser import _PinnedRuntime

    return _PinnedRuntime()


@pytest.fixture(scope="module")
def sectioned_site_url(tmp_path_factory: pytest.TempPathFactory) -> Iterator[str]:
    """Parts that hold results of their own beside sections: Algebra 4 beside 4 sections of 8, Topology 12 beside 2
    sections of 4, each run of results a chain."""
    from mkdocs.commands.build import build
    from mkdocs.config import load_config

    def article(path: Path, title: str, uses: str | None) -> None:
        depends = f"- [{uses}]({uses.lower().replace(' ', '-')}.md)\n" if uses else "No prerequisites.\n"
        write_annotated(path, f"---\ndeclaration: theorem\n---\n\n# {title}\n\nA statement.\n\n## Depends on\n\n{depends}")

    project = tmp_path_factory.mktemp("sectioned-site") / "project"
    scaffold_project(project, title="Sectioned fixture")
    roadmap = project / "blueprint/roadmap"
    (roadmap / "README.md").write_text(
        "# Sectioned roadmap\n\n- [Algebra](algebra/README.md)\n- [Topology](topology/README.md)\n", encoding="utf-8",
    )
    for chapter, own, sections, size in (("algebra", 4, 4, 8), ("topology", 12, 2, 4)):
        folder = roadmap / chapter
        folder.mkdir()
        links = "".join(f"- [Own {n}](own-{n}.md)\n" for n in range(own))
        links += "".join(f"- [Section {n}](s{n}/README.md)\n" for n in range(sections))
        (folder / "README.md").write_text(f"# {chapter.title()}\n\n{links}", encoding="utf-8")
        for n in range(own):
            article(folder / f"own-{n}.md", f"Own {n}", f"Own {n - 1}" if n else None)
        for section in range(sections):
            inside = folder / f"s{section}"
            inside.mkdir()
            steps = "".join(f"- [Step {n}](step-{n}.md)\n" for n in range(size))
            (inside / "README.md").write_text(f"# Section {section}\n\n{steps}", encoding="utf-8")
            for n in range(size):
                article(inside / f"step-{n}.md", f"Step {n}", f"Step {n - 1}" if n else None)
    render_site(project / "blueprint", project / "site-src")
    build(load_config(config_file=str(project / "mkdocs.yml")))
    with _served(project / "site") as url:
        yield url


@pytest.fixture(scope="module")
def chapters_site_url(request: pytest.FixtureRequest, tmp_path_factory: pytest.TempPathFactory) -> Iterator[str]:
    """Chapters of chained results, as many results each as the test's parameter lists. The first chapter is Algebra,
    and each chapter's first two results are Base and Result, as in the sample."""
    from mkdocs.commands.build import build
    from mkdocs.config import load_config

    sizes = request.param
    project = tmp_path_factory.mktemp("chapters-site") / "project"
    scaffold_project(project, title="Chapters fixture")
    roadmap = project / "blueprint/roadmap"
    chapters = ["algebra", "topology", "geometry"][:len(sizes)] + [f"part-{n}" for n in range(3, len(sizes))]
    (roadmap / "README.md").write_text(
        "# Chapters roadmap\n\n" + "".join(f"- [{name.title()}]({name}/README.md)\n" for name in chapters),
        encoding="utf-8",
    )
    for chapter, size in zip(chapters, sizes, strict=True):
        results = ["base", "result", *(f"step-{n}" for n in range(2, size))][:size]
        folder = roadmap / chapter
        folder.mkdir()
        (folder / "README.md").write_text(
            f"# {chapter.title()}\n\n" + "".join(f"- [{name.title()}]({name}.md)\n" for name in results),
            encoding="utf-8",
        )
        for n, name in enumerate(results):
            depends = f"- [{results[n - 1].title()}]({results[n - 1]}.md)\n" if n else "No prerequisites.\n"
            write_annotated(
                folder / f"{name}.md",
                f"---\ndeclaration: theorem\n---\n\n# {name.title()}\n\nA statement.\n\n## Depends on\n\n{depends}",
            )
    render_site(project / "blueprint", project / "site-src")
    build(load_config(config_file=str(project / "mkdocs.yml")))
    with _served(project / "site") as url:
        yield url


def _assert_native_handle_math(page: object) -> None:
    handle = page.locator(".bp-reading-pane > .bp-dag-sheet-handle")
    assert page.evaluate("AutoformMath.refresh(document.querySelector('.bp-dag-sheet-handle'))") is True
    title = handle.locator(".bp-dag-sheet-title")
    playwright.expect(title.locator(".arithmatex")).to_have_count(1)
    playwright.expect(title.locator(".arithmatex")).to_have_attribute("data-autoform-math-source", r"\(\ZZ/n\)")
    playwright.expect(title.locator("mjx-container")).to_have_count(1)
    playwright.expect(title.locator("mjx-c.mjx-c2124")).to_have_count(1)
    assert title.locator("mjx-c").evaluate_all("""nodes=>nodes.length>=3&&nodes.every(node=>
      !['none','normal',''].includes(getComputedStyle(node,'::before').content))""")
    playwright.expect(title.locator("code")).to_have_text("$literal$")
    assert r"\(" not in title.inner_text() and r"\ZZ" not in title.inner_text()
    assert title.locator("code .arithmatex,code mjx-container,[tabindex],[role=application],mjx-merror,merror").count() == 0
    playwright.expect(handle.locator(".bp-dag-swatch")).to_have_count(0)
    assert page.evaluate("MathJax.version") == "3.2.2"
    _assert_hit(page, handle)
    handle.focus()
    assert page.evaluate("AutoformMath.refresh(document.querySelector('.bp-dag-sheet-handle'))") is True
    playwright.expect(handle).to_be_focused()


@pytest.mark.parametrize("entrance", ["chapter-heading", "catalogue"])
def test_phone_peek_typesets_the_pages_own_chapter_title_without_borrowing_a_catalogue_status(
    mobile_page: object, marked_math_site_url: str, marked_math_runtime: object, entrance: str,
) -> None:
    from tests.ui.test_integrated_explorer_browser import _routes
    from tests.ui.test_integrated_selected_focus_browser import _complete_source, _published_source

    page, base = mobile_page, marked_math_site_url
    scope = _site_route(page, base, "algebra")
    response = page.request.get(scope)
    assert response.ok
    tree = html5lib.parse(response.text(), namespaceHTMLElements=False)
    source = next(node for node in tree.iter() if "bp-reading-source" in node.get("class", "").split())
    page_title = source.get("data-page-title")
    assert page_title
    if entrance == "catalogue":
        record = _site_record(page, base, "algebra/catalog")
        assert record["result"] is False and record["scope"] == "algebra"
        assert record["title"] != _TITLE_MATH_SCOPE
        canonical = _site_route(page, base, "algebra/catalog")
    else:
        anchor = next(source.iter("h1")).get("id")
        assert anchor and anchor != urlsplit(_site_route(page, base, "algebra/result")).fragment
        canonical = urlsplit(scope)._replace(fragment=anchor).geturl()
    expected, home_source = _published_source(page, canonical), _published_source(page, base + "/index.html")
    documents: list[str] = []
    page.on("request", lambda request: documents.append(request.url) if request.resource_type == "document" else None)
    _routes(page, base, marked_math_runtime, graph_client=True)
    page.goto(canonical)
    _ready_site(page)
    page.evaluate("window.__chapterHandleDocument=document")
    _complete_source(page, expected)
    # Render writes the page's own title as text, since nothing typesets it, and the tab reads it as it is.
    assert page_title == "Groups ZZ/n and code $literal$" and page.title() == page_title
    _close_phone_reading(page)
    _paint_frame(page)
    _assert_native_handle_math(page)
    assert page.url == canonical
    home = page.locator(".bp-dag-breadcrumb .bp-dag-book")
    playwright.expect(home).to_have_attribute("href", base + "/index.html")
    _assert_hit(page, home)
    home.click()
    page.wait_for_url(base + "/index.html")
    _complete_source(page, home_source)
    page.go_back()
    page.wait_for_url(canonical)
    # History commits its URL before the captured reader is reconciled.
    # Wait for this source's actual owner and full card count, not just H1 count.
    restored = page.locator('.bp-reading-body > .bp-reading-source[data-autoform-node-id="algebra"]')
    playwright.expect(restored).to_have_count(1)
    playwright.expect(restored.locator(".bp-thmwrapper")).to_have_count(len(expected["cards"]))
    _complete_source(page, expected)
    _paint_frame(page)
    _assert_native_handle_math(page)
    assert page.evaluate("document===__chapterHandleDocument") is True
    assert documents == [scope.split("#", 1)[0]]


def _consumer_ready(page: object, consumer: _ExplorerConsumer, node_id: str = "chapter") -> None:
    page.locator(".bp-dag-integrated .bp-dag-stage").wait_for(state="attached")
    playwright.expect(page.locator(".bp-reading-body > .bp-reading-source")).to_have_count(1)
    playwright.expect(page.locator(".bp-explorer-page > .bp-reading-source")).to_have_count(0)
    playwright.expect(page.locator(".bp-reading-body h1")).to_have_text(consumer.heading(node_id))
    playwright.expect(page).to_have_title(consumer.title(node_id))
    page.wait_for_function("document.querySelector('.bp-dag-integrated')?.getAttribute('aria-busy') !== 'true'")


def _open_consumer(page: object, consumer: _ExplorerConsumer, node_id: str = "chapter", *, suffix: str = "") -> None:
    _offline(page, consumer.url)
    page.goto(consumer.route(node_id) + suffix)
    _consumer_ready(page, consumer, node_id)


def _consumer_selected(page: object, consumer: _ExplorerConsumer, node_id: str) -> object:
    """The book has selected ``node_id``, and the whole map has followed it there and selected its card."""
    _consumer_ready(page, consumer, node_id)
    host = page.locator(".bp-dag-viewer")
    playwright.expect(host).to_have_attribute("data-map-start", node_id)
    playwright.expect(host).to_have_class(re.compile(r"\bbp-dag-has-selection\b"))
    # Attached rather than visible: on a phone the half reader may cover the card.
    control = page.locator(f'.bp-whole-map .pm-result.pm-selected[data-result="{node_id}"]')
    playwright.expect(control).to_have_count(1)
    anchor = unquote(urlsplit(consumer.route(node_id)).fragment)
    if anchor:
        # A statement's anchor is on its card's heading, and the card is the current reading.
        current = f'.bp-reading-body .bp-reading-current [id="{anchor}"], .bp-reading-body [id="{anchor}"].bp-reading-current'
        playwright.expect(page.locator(current)).to_have_count(1)
    return control


def _map_card(page: object, node_id: str) -> object:
    """The whole map's card for ``node_id``, once the map has followed the book there and selected it."""
    playwright.expect(page.locator(".bp-dag-viewer")).to_have_attribute("data-map-start", node_id)
    card = page.locator(f'.bp-whole-map .pm-result.pm-selected[data-result="{node_id}"]')
    playwright.expect(card).to_be_visible()
    # Once the map's flight there has settled and the card takes clicks.
    card.click(trial=True)
    return card


def _load_search_index(page: object) -> object:
    """Focus the search box and wait until no whole-roadmap index load is in flight.

    The router loads the index before the explorer mounts. After a failed
    load, focus retries and marks the box aria-busy in the same handler, so
    the busy state clearing means that retry has finished.
    """
    search = page.locator(".bp-dag-search")
    search.focus()
    playwright.expect(search).not_to_have_attribute("aria-busy", "true")
    return search


def _browse_contents(page: object, action: str) -> None:
    """Use a real source-choice menu, or the direct statements action when no sources exist."""
    toggle = page.locator(".bp-dag-browse > .bp-dag-button")
    popover = page.locator(".bp-dag-browse-popover")
    playwright.expect(popover).to_be_hidden()
    if toggle.get_attribute("aria-controls") is None:
        assert action in {"All statements", "Statements in this section"}
        playwright.expect(toggle).to_have_attribute("aria-label", "Browse statements")
        toggle.click()
        playwright.expect(popover).to_be_hidden()
        playwright.expect(page.locator(".bp-dag-inventory")).to_be_visible()
        return
    toggle.click()
    playwright.expect(toggle).to_have_attribute("aria-expanded", "true")
    playwright.expect(popover).to_be_visible()
    popover.get_by_role("button", name=action, exact=True).click()
    playwright.expect(toggle).to_have_attribute("aria-expanded", "false")
    playwright.expect(popover).to_be_hidden()


def test_mobile_node_interaction_and_selected_sheet_collapse(mobile_page: object, explorer_consumer: _ExplorerConsumer) -> None:
    page = mobile_page
    _open_consumer(page, explorer_consumer)
    # With the reader at its peek, the chapter's part is in reach on the map, and a tap on a card opens that result.
    _close_phone_reading(page)
    playwright.expect(page.locator('.bp-whole-map .pm-part.pm-focus[data-part="chapter"]')).to_have_count(1)
    page.locator('.bp-whole-map .pm-result[data-result="chapter/middle"]').tap()
    _consumer_selected(page, explorer_consumer, "chapter/middle")
    # The map's card names the result and its status, never the internal id. The half reader covers it on a phone.
    card = page.locator('.bp-whole-map .pm-result.pm-selected[data-result="chapter/middle"]')
    playwright.expect(card).to_have_attribute("aria-label", "Middle lemma, ready to prove")
    reader = page.locator(".bp-reading-body")
    playwright.expect(reader.locator("h1")).to_have_text(explorer_consumer.heading("chapter/middle"))
    playwright.expect(_reading_card(page, "chapter/middle")).to_contain_text("Middle lemma")
    handle, inner = page.locator(".bp-dag-sheet-handle"), page.locator(".bp-dag-inspector-inner")
    playwright.expect(handle).to_have_attribute("aria-expanded", "true")
    playwright.expect(handle).to_have_attribute("aria-controls", inner.get_attribute("id"))
    assert inner.get_attribute("aria-hidden") is None and inner.get_attribute("inert") is None
    assert page.url == explorer_consumer.route("chapter/middle")
    _assert_hit(page, handle)
    # The reader opens at half; a tap covers the map and the next returns to the peek.
    handle.tap()
    playwright.expect(page.locator(".bp-dag-viewer")).to_have_class(re.compile(r"\bbp-dag-sheet-full\b"))
    handle.tap()
    playwright.expect(handle).to_have_attribute("aria-expanded", "false")
    playwright.expect(inner).to_have_attribute("aria-hidden", "true")
    playwright.expect(inner).to_have_attribute("inert", "")
    playwright.expect(page.locator(".bp-dag-viewer")).to_have_attribute("data-map-start", "chapter/middle")
    handle.focus()
    page.keyboard.press("Tab")
    assert not inner.evaluate("element => element.contains(document.activeElement)")
    # Collapse never replaces the theorem by the former short summary inspector.
    playwright.expect(reader.locator("h1")).to_have_text(explorer_consumer.heading("chapter/middle"))


def test_app_layout_fills_the_browser_viewport(desktop_page: object, explorer_consumer: _ExplorerConsumer) -> None:
    page = desktop_page
    page.set_viewport_size({"width": 1440, "height": 900})
    _open_consumer(page, explorer_consumer)
    viewer = page.locator(".bp-dag-viewer").bounding_box()
    assert viewer is not None and viewer["x"] <= 1 and viewer["y"] <= 1
    assert viewer["width"] >= 1430 and viewer["height"] >= 890
    rail, stage, reader = (page.locator(selector).bounding_box() for selector in (
        ".bp-dag-navigation", ".bp-dag-stage", ".bp-reading-pane",
    ))
    assert rail is not None and stage is not None and reader is not None
    assert rail["x"] + rail["width"] <= stage["x"] + 1
    assert stage["x"] + stage["width"] <= reader["x"] + 1
    assert stage["width"] >= 550 and reader["width"] >= 340
    # The map is a landmark of its own.
    playwright.expect(page.locator(".bp-dag-stage")).to_have_attribute("role", "region")
    playwright.expect(page.locator(".bp-dag-stage")).to_have_attribute("aria-label", "Map")


def test_an_atlas_source_inventory_opens_its_module_through_its_native_permalink(
    desktop_page: object, explorer_consumer: _ExplorerConsumer,
) -> None:
    page = desktop_page
    page.set_viewport_size({"width": 1440, "height": 900})
    # Source inventories keep their honest authored role, never a proof-status summary.
    _open_consumer(page, explorer_consumer, "atlas")
    _browse_contents(page, "Source texts")
    row = page.locator(".bp-dag-inventory-row", has_text="Library inventory")
    row.click()
    _consumer_ready(page, explorer_consumer, "atlas/library")
    # The publisher inlines this inventory into its source chapter. Activate
    # its existing native permalink, not a fictitious standalone index link.
    inventory = _reading_card(page, "atlas/library/module")
    permalink = inventory.locator("a.bp-permalink")
    playwright.expect(permalink).to_have_count(1)
    assert urljoin(page.url, permalink.get_attribute("href")) == explorer_consumer.route("atlas/library/module")
    permalink.scroll_into_view_if_needed()
    permalink.hover()
    _assert_hit(page, permalink)
    permalink.click()
    _consumer_ready(page, explorer_consumer, "atlas/library/module")
    playwright.expect(page.locator(".bp-reading-body")).to_contain_text("not a mathematical proof")


def test_a_catalog_reads_its_full_inventory(desktop_page: object, explorer_consumer: _ExplorerConsumer) -> None:
    page = desktop_page
    _open_consumer(page, explorer_consumer, "topics/library")
    # The full reading inventory supersedes the removed eight-name summary cap.
    for name in ["Topology.«open, closed»", *(f"Topology.lemma{n}" for n in range(2, 11))]:
        playwright.expect(page.locator(".bp-reading-body")).to_contain_text(name)


def test_a_roadmap_without_articles_says_so(desktop_page: object, empty_consumer_url: str) -> None:
    page = desktop_page
    _offline(page, empty_consumer_url)
    page.goto(empty_consumer_url + "/wiki/index.html")
    page.locator(".bp-dag-integrated .bp-dag-stage").wait_for()
    empty = page.locator(".bp-whole-map .pm-hint")
    playwright.expect(empty).to_be_visible()
    playwright.expect(empty).to_have_text("Nothing is on the map yet: the roadmap has no results.")
    # The notice reads across the stage's middle, not down a column one word wide.
    box = empty.bounding_box()
    assert box is not None and box["width"] > 160, box
    playwright.expect(page.locator(".bp-reading-body")).to_contain_text("No mathematical articles are authored yet.")


def test_an_oversized_flat_scope_opens_on_the_whole_map_beside_its_reader(
    desktop_page: object, explorer_consumer: _ExplorerConsumer
) -> None:
    """A topic of 1,000 statements, too many for the explorer's own drawing, opens on the whole map, not a list."""
    page = desktop_page
    page.set_viewport_size({"width": 1440, "height": 900})
    _open_consumer(page, explorer_consumer, "flat")
    playwright.expect(page.locator(".bp-dag-stage")).to_be_visible()
    playwright.expect(page.locator('.bp-whole-map .pm-part.pm-focus[data-part="flat"]')).to_have_count(1)
    playwright.expect(page.get_by_role("button", name="Back to map", exact=True)).to_be_hidden()
    # The oversized chapter opens with its reader, not a map-first overview.
    playwright.expect(page.locator(".bp-dag-viewer")).not_to_have_class(re.compile(r"\bbp-dag-overview-only\b"))
    reader = page.locator(".bp-reading-pane").bounding_box()
    assert reader is not None and reader["width"] >= 340, reader
    _browse_contents(page, "Statements in this section")
    playwright.expect(page.get_by_role("button", name="Back to map", exact=True)).to_be_enabled()
    playwright.expect(page.locator(".bp-dag-inventory-summary")).to_have_text("100 of 1,000")
    playwright.expect(page.locator(".bp-dag-inventory-row")).to_have_count(100)
    playwright.expect(page.locator(".bp-reading-body")).to_contain_text("Every item below is an authored not-ready statement")


def test_choosing_from_contents_keeps_the_readers_place_and_focus(desktop_page: object, explorer_consumer: _ExplorerConsumer) -> None:
    """Back restores an actual paginated Results row, not the former summary-only inspector."""
    page = desktop_page
    _open_consumer(page, explorer_consumer, "flat")
    _browse_contents(page, "Statements in this section")
    page.locator(".bp-dag-inventory > .bp-dag-load-more").click()
    # Paging moves focus to the first new row rather than leaving it on the button below them.
    playwright.expect(page.locator(".bp-dag-inventory-row").nth(100)).to_be_focused()
    row = page.locator('.bp-dag-inventory-row[data-inventory-node-id="flat/item-0150"]')
    scroll = page.locator(".bp-dag-inventory-scroll")
    row.scroll_into_view_if_needed()
    row.focus()
    offset = scroll.evaluate("element => {element.scrollTop += 40;return element.scrollTop;}")
    assert offset > 0
    page.evaluate("window.__consumerDocument=document")
    row.press("Enter")
    _consumer_selected(page, explorer_consumer, "flat/item-0150")
    # Focus lands on the chosen statement, which the reader scrolled to, not on the page title above it.
    playwright.expect(page.locator(".bp-reading-body .bp-reading-current .bp-thmheading")).to_be_focused()
    playwright.expect(_reading_card(page, "flat/item-0150")).to_contain_text("complete reading page")
    page.go_back()
    _consumer_ready(page, explorer_consumer, "flat")
    playwright.expect(page.locator(".bp-dag-inventory-summary")).to_have_text("200 of 1,000")
    playwright.expect(row).to_be_focused()
    assert abs(scroll.evaluate("element => element.scrollTop") - offset) < 1
    playwright.expect(row).to_be_in_viewport()
    assert page.evaluate("document===window.__consumerDocument") is True
    # The complete article comes back without discarding the restored list entry.
    page.go_forward()
    _consumer_selected(page, explorer_consumer, "flat/item-0150")
    page.go_back()
    _consumer_ready(page, explorer_consumer, "flat")
    playwright.expect(row).to_be_focused()
    assert abs(scroll.evaluate("element => element.scrollTop") - offset) < 1


def test_phone_selection_opens_the_reader_at_half_and_returns_to_a_reachable_selected_map(
    mobile_page: object, explorer_consumer: _ExplorerConsumer,
) -> None:
    page = mobile_page
    _open_consumer(page, explorer_consumer)
    page.evaluate("window.__consumerDocument=document")
    search = _load_search_index(page)
    search.fill("Target theorem")
    search.press("Enter")
    _consumer_selected(page, explorer_consumer, "chapter/target")
    playwright.expect(page.locator(".bp-reading-body .bp-reading-current .bp-thmheading")).to_be_focused()
    node = _map_card(page, "chapter/target")
    sheet, body = page.locator(".bp-reading-pane").bounding_box(), page.locator(".bp-dag-body").bounding_box()
    assert sheet is not None and body is not None
    # The three-position sheet opens a selection at half, leaving the top 45%
    # to the map with the selected card above the sheet.
    assert sheet["y"] == pytest.approx(body["y"] + body["height"] * .45, abs=2) and abs(sheet["height"] - body["height"]) < 1
    selected = node.bounding_box()
    assert selected is not None and selected["y"] + selected["height"] <= sheet["y"]
    playwright.expect(_reading_card(page, "chapter/target")).to_contain_text("Final sentence of the complete target statement.")
    _close_phone_reading(page)
    box, peek, stage = node.bounding_box(), page.locator(".bp-dag-sheet-handle").bounding_box(), page.locator(".bp-dag-stage").bounding_box()
    assert box is not None and peek is not None and stage is not None
    assert stage["x"] <= box["x"] and box["x"] + box["width"] <= stage["x"] + stage["width"]
    assert stage["y"] <= box["y"] and box["y"] + box["height"] <= peek["y"]
    _assert_hit(page, node)
    playwright.expect(page.locator(".bp-dag-viewer")).to_have_attribute("data-map-start", "chapter/target")
    assert page.evaluate("document===window.__consumerDocument") is True



def test_a_phone_that_follows_a_link_to_a_statement_keeps_its_trail_and_search_on_screen(
    mobile_page: object, explorer_consumer: _ExplorerConsumer,
) -> None:
    """The half reader hangs below the viewer, and a statement's anchor scrolled the whole explorer up off its trail and search."""
    page = mobile_page
    _open_consumer(page, explorer_consumer)
    page.goto(explorer_consumer.route("chapter/target"))
    _consumer_selected(page, explorer_consumer, "chapter/target")
    page.wait_for_timeout(300)
    assert page.evaluate("document.querySelector('.bp-dag-viewer').scrollTop") == 0
    for selector in (".bp-dag-breadcrumb", ".bp-dag-search"):
        box = page.locator(selector).bounding_box()
        assert box is not None and box["y"] >= 0, selector
    # A fresh load of the same link takes the browser's own anchor scroll.
    page.reload()
    _consumer_selected(page, explorer_consumer, "chapter/target")
    page.wait_for_timeout(300)
    assert page.evaluate("document.querySelector('.bp-dag-viewer').scrollTop") == 0
    box = page.locator(".bp-dag-search").bounding_box()
    assert box is not None and box["y"] >= 0

def test_mobile_contents_pagination_stays_above_the_collapsed_sheet(mobile_page: object, explorer_consumer: _ExplorerConsumer) -> None:
    page = mobile_page
    _open_consumer(page, explorer_consumer, "flat")
    _browse_contents(page, "Statements in this section")
    _close_phone_reading(page)
    more = page.locator(".bp-dag-inventory > .bp-dag-load-more")
    more.scroll_into_view_if_needed()
    _assert_hit(page, more)
    box, handle = more.bounding_box(), page.locator(".bp-dag-sheet-handle").bounding_box()
    assert box is not None and handle is not None and box["y"] + box["height"] <= handle["y"]
    more.tap()
    playwright.expect(page.locator(".bp-dag-inventory-summary")).to_have_text("200 of 1,000")


def test_a_books_own_area_map_presses_nothing_and_a_list_presses_only_its_browse_choice(
    desktop_page: object, explorer_consumer: _ExplorerConsumer,
) -> None:
    """Two views once read as pressed on a book's area map. With Back to map and Browse, the map offers no way back to
    itself and presses nothing, and a list presses only its own Browse choice."""
    page = desktop_page
    page.set_viewport_size({"width": 1440, "height": 900})
    _open_consumer(page, explorer_consumer, "atlas")
    pressed = page.get_by_role("group", name="Dependency explorer controls", exact=True).locator('[aria-pressed="true"]')
    back = page.get_by_role("button", name="Back to map", exact=True)
    playwright.expect(pressed).to_have_count(0)
    playwright.expect(back).to_be_hidden()
    _browse_contents(page, "Statements in this section")
    playwright.expect(pressed).to_have_count(1)
    playwright.expect(pressed).to_have_text("Statements in this section")
    back.click()
    playwright.expect(back).to_be_hidden()
    playwright.expect(pressed).to_have_count(0)


@pytest.mark.parametrize("node_id", ["chapter/middle", "chapter"])
def test_back_to_map_from_a_statement_list_focuses_the_whole_map(
    desktop_page: object, explorer_consumer: _ExplorerConsumer, node_id: str,
) -> None:
    """Back to map hands focus to the whole map: to the card it has selected, or else to the map itself."""
    page = desktop_page
    page.emulate_media(reduced_motion="reduce")
    _open_consumer(page, explorer_consumer, node_id)
    target = page.locator(f'.bp-whole-map .pm-result.pm-selected[data-result="{node_id}"]')
    if node_id == "chapter":
        # A topic's page opens the topic on the map and selects no card, so the map itself takes focus.
        playwright.expect(page.locator('.bp-whole-map .pm-part.pm-focus[data-part="chapter"]')).to_have_count(1)
        target = page.locator(".bp-whole-map .pm-stage > svg")
    playwright.expect(target).to_have_count(1)
    # A part file arriving while the list hides the map redraws it without its card, so let the map load first.
    page.wait_for_load_state("networkidle")
    _browse_contents(page, "Statements in this section")
    back = page.get_by_role("button", name="Back to map", exact=True)
    back.click()
    playwright.expect(back).to_be_hidden()
    playwright.expect(target).to_be_focused()


def test_a_map_that_cannot_load_leaves_one_notice_and_back_to_map_focuses_the_filter(
    desktop_page: object, explorer_consumer: _ExplorerConsumer,
) -> None:
    """Without the whole map the stage says so once, the lists still work, and Back to map leaves focus on the filter."""
    page = desktop_page
    page.route("**/javascripts/project-map.js", lambda route: route.abort())
    _open_consumer(page, explorer_consumer, "chapter/middle")
    notice = page.locator(".bp-dag-stage > .bp-dag-map-unavailable")
    playwright.expect(notice).to_have_count(1)
    playwright.expect(notice).to_have_text("The map could not load. Contents, search and the statement lists still work.")
    playwright.expect(notice).to_have_attribute("role", "status")
    playwright.expect(notice).to_be_visible()
    playwright.expect(page.locator(".bp-whole-map")).to_have_count(0)
    _browse_contents(page, "Statements in this section")
    playwright.expect(page.locator(".bp-dag-inventory-summary")).to_have_text("63 statements")
    back = page.get_by_role("button", name="Back to map", exact=True)
    back.click()
    playwright.expect(back).to_be_hidden()
    playwright.expect(page.locator(".bp-dag-filter-summary")).to_be_focused()
    playwright.expect(notice).to_have_count(1)
    playwright.expect(notice).to_be_visible()
    # It shows whole in the middle of the stage, on the narrowest stage beside the reader too.
    for width in (1280, 721):
        page.set_viewport_size({"width": width, "height": 900})
        _paint_frame(page)
        stage, box = page.locator(".bp-dag-stage").bounding_box(), notice.bounding_box()
        assert stage is not None and box is not None
        for start, size in (("x", "width"), ("y", "height")):
            within = stage[start] <= box[start] and box[start] + box[size] <= stage[start] + stage[size]
            centred = box[start] + box[size] / 2 == pytest.approx(stage[start] + stage[size] / 2, abs=1)
            assert within and centred, (width, stage, box)


def test_a_map_that_stops_after_making_its_host_still_leaves_the_notice(
    webkit_browser: object, explorer_consumer: _ExplorerConsumer,
) -> None:
    """The map makes its host in the stage first, so a script that throws after that never marks it set up."""
    stub = (
        "(function () { var host = document.createElement('div'); host.className = 'bp-whole-map';"
        " document.querySelector('[data-whole-map] .bp-dag-stage').appendChild(host);"
        " throw new Error('the map stopped partway'); })();"
    )
    # Its own page: the shared one fails on any uncaught page error, and this script throws one on purpose.
    context = webkit_browser.new_context(viewport={"width": 1280, "height": 900})
    errors: list[str] = []
    page = context.new_page()
    page.on("pageerror", lambda error: errors.append(str(error)))
    page.route("**/javascripts/project-map.js", lambda route: route.fulfill(content_type="text/javascript", body=stub))
    try:
        _open_consumer(page, explorer_consumer, "chapter/middle")
        notice = page.locator(".bp-dag-stage > .bp-dag-map-unavailable")
        playwright.expect(notice).to_have_count(1)
        playwright.expect(notice).to_be_visible()
        playwright.expect(page.locator(".bp-whole-map")).to_have_count(1)
    finally:
        context.close()
    assert len(errors) == 1 and "the map stopped partway" in errors[0], errors


def test_back_restores_a_phone_reader_at_half_rather_than_carrying_full_over(
    mobile_page: object, explorer_consumer: _ExplorerConsumer,
) -> None:
    """History keeps only whether the reader was open, so Back restored it with the page's current position: full leaked onto
    an entry that was left at half."""
    page = mobile_page
    _open_consumer(page, explorer_consumer, "chapter/middle")
    host, handle = page.locator(".bp-dag-viewer"), page.locator(".bp-dag-sheet-handle")
    playwright.expect(host).to_have_class(re.compile(r"\bbp-dag-sheet-open\b"))
    _open_dependency(_reading_card(page, "chapter/middle"), explorer_consumer, "chapter/foundation").click()
    _consumer_ready(page, explorer_consumer, "chapter/foundation")
    playwright.expect(handle).to_have_attribute("title", "Expand reading")
    handle.click()
    playwright.expect(host).to_have_class(re.compile(r"\bbp-dag-sheet-full\b"))
    page.go_back()
    _consumer_ready(page, explorer_consumer, "chapter/middle")
    playwright.expect(host).to_have_class(re.compile(r"\bbp-dag-sheet-open\b"))
    playwright.expect(host).not_to_have_class(re.compile(r"\bbp-dag-sheet-full\b"))
    playwright.expect(handle).to_have_attribute("title", "Expand reading")


def test_search_keyboard_navigation_and_focus(desktop_page: object, explorer_consumer: _ExplorerConsumer) -> None:
    page = desktop_page
    _open_consumer(page, explorer_consumer)
    search = _load_search_index(page)
    results, announcement = page.locator(".bp-dag-search-results"), page.locator("p.bp-dag-sr-only[aria-live]")
    # Screen readers hear the count as it changes, without losing their place.
    playwright.expect(announcement).to_have_attribute("aria-live", "polite")
    assert search.get_attribute("aria-expanded") is None
    search.fill("no such node")
    playwright.expect(announcement).to_have_text("No results")
    search.fill("middle")
    expected = sum("middle" in " ".join(str(record.get(field, "")) for field in ("title", "id", "lean", "summary")).lower()
                   for record in explorer_consumer.records.values())
    playwright.expect(announcement).to_have_text(f"{expected} results")
    playwright.expect(results).to_be_visible()
    search.press("ArrowDown")
    result = page.locator(".bp-dag-result").first
    playwright.expect(result).to_be_focused()
    # Keyboard focus is one solid 2px line in the link's blue, on a button as on a native link.
    ring = [True, "solid", "2px", _ink(page, "var(--dag-link)")]
    assert _ring(result) == ring
    result.press("Escape")
    playwright.expect(search).to_be_focused()
    playwright.expect(results).to_be_hidden()
    search.press("ArrowDown")
    playwright.expect(result).to_be_focused()
    browse = page.locator(".bp-dag-browse > .bp-dag-button")
    browse.focus()
    playwright.expect(results).to_be_hidden()
    # Browse, one of the toolbar's buttons, draws the same ring when the keyboard reaches it.
    page.keyboard.press("Shift+Tab")
    page.keyboard.press("Tab")
    playwright.expect(browse).to_be_focused()
    assert _ring(browse) == ring
    search.fill("Target theorem")
    page.evaluate("window.__consumerDocument=document")
    search.press("Enter")
    _consumer_selected(page, explorer_consumer, "chapter/target")
    playwright.expect(page.locator(".bp-reading-body .bp-reading-current .bp-thmheading")).to_be_focused()
    assert page.url == explorer_consumer.route("chapter/target")
    assert page.evaluate("document===window.__consumerDocument") is True
    # The statement being read has a 3px bar in ink down its left edge, not the blue of focus and links.
    current = page.locator(".bp-reading-body .bp-reading-current")
    bar = current.evaluate("node => getComputedStyle(node).boxShadow")
    assert bar == _ink(page, "var(--dag-fg)") + " 3px 0px 0px 0px inset"
    link = page.locator(".bp-dag-navigation-link").first
    link.focus()
    page.keyboard.press("Shift+Tab")
    page.keyboard.press("Tab")
    playwright.expect(link).to_be_focused()
    assert _ring(link) == ring


def test_a_search_result_chosen_with_the_keyboard_gives_focus_to_its_statements_heading(
    desktop_page: object, explorer_consumer: _ExplorerConsumer,
) -> None:
    """A result chosen with Enter keeps focus as its list closes, until the browser's next rendering update. A statement
    on a page already loaded opens before that, so the route finds focus on the result; it falls to the page's body
    while the reading's formulas are set, and the statement's heading still takes it."""
    page = desktop_page
    _open_consumer(page, explorer_consumer)
    search = _load_search_index(page)
    search.fill("Middle lemma")
    search.press("Enter")
    _consumer_selected(page, explorer_consumer, "chapter/middle")
    search.fill("Target theorem")
    search.press("ArrowDown")
    result = page.locator(".bp-dag-result").first
    playwright.expect(result).to_be_focused()
    # The reading's formulas set only when the test lets them.
    page.evaluate("""() => { window.__held = [];
      const hold = () => new Promise(set => window.__held.push(set));
      window.AutoformMath = Object.assign(window.AutoformMath || {}, {refresh: hold}); }""")
    result.press("Enter")
    playwright.expect(page.locator(".bp-dag-viewer")).to_have_attribute("data-map-start", "chapter/target")
    page.wait_for_function("document.activeElement === document.body")
    page.evaluate("() => window.__held.splice(0).forEach(set => set(true))")
    _consumer_selected(page, explorer_consumer, "chapter/target")
    playwright.expect(page.locator(".bp-reading-body .bp-reading-current .bp-thmheading")).to_be_focused()


def test_a_search_result_in_this_view_selects_the_drawn_node(desktop_page: object, explorer_consumer: _ExplorerConsumer) -> None:
    page = desktop_page
    _open_consumer(page, explorer_consumer)
    search = _load_search_index(page)
    page.evaluate("window.__consumerDocument=document")
    for query, node_id in (("Target theorem", "chapter/target"), ("Middle lemma", "chapter/middle")):
        search.fill(query)
        if node_id.endswith("target"):
            search.press("Enter")
        else:
            page.locator(f'.bp-dag-result[data-result-id="{node_id}"]').click()
        _consumer_selected(page, explorer_consumer, node_id)
        playwright.expect(page.locator(".bp-reading-body .bp-reading-current .bp-thmheading")).to_be_focused()
        _assert_hit(page, _map_card(page, node_id))
        assert page.locator(".bp-whole-map .pm-result").count() > 1
        assert page.url == explorer_consumer.route(node_id)
        assert page.evaluate("document===window.__consumerDocument") is True


def test_a_result_neither_drawn_here_nor_safely_linked_selects_nothing(desktop_page: object, explorer_consumer: _ExplorerConsumer) -> None:
    page = desktop_page
    def add_unlinked_record(route: object) -> None:
        index = route.fetch().json()
        index["nodes"].append({"id": "elsewhere/unlinked", "kind": "node", "status": "planned",
                               "title": "Unlinked result", "url": None, "route": None})
        route.fulfill(json=index)
    page.route("**/dependencies/index.json", add_unlinked_record)
    _open_consumer(page, explorer_consumer)
    search = _load_search_index(page)
    search.fill("Unlinked result")
    url = page.url
    source = page.locator(".bp-reading-body").inner_text()
    page.locator(".bp-dag-result", has_text="Unlinked result").click()
    playwright.expect(page.locator(".bp-dag-error")).to_contain_text("Could not")
    playwright.expect(page.locator(".bp-dag-has-selection")).to_have_count(0)
    assert page.url == url and page.locator(".bp-reading-body").inner_text() == source


def test_a_contents_query_lists_only_this_scope(desktop_page: object, explorer_consumer: _ExplorerConsumer) -> None:
    page = desktop_page
    _open_consumer(page, explorer_consumer)
    search = _load_search_index(page)
    _browse_contents(page, "Statements in this section")
    search.fill("theorem")
    playwright.expect(page.locator(".bp-dag-inventory-title")).to_have_text(["Target theorem"])
    playwright.expect(page.locator(".bp-dag-inventory-summary")).to_have_text("1 statement · search the whole roadmap")
    results = page.locator(".bp-dag-search-results")
    playwright.expect(results).to_be_hidden()
    search.press("ArrowDown")
    playwright.expect(page.locator(".bp-dag-result").first).to_be_focused()
    page.keyboard.press("Escape")
    playwright.expect(results).to_be_hidden()
    page.get_by_role("button", name="search the whole roadmap").click()
    playwright.expect(results.locator('.bp-dag-result[data-result-id="remote/deep-theorem"]')).to_be_visible()


def test_wide_search_results_keep_a_rows_status_near_its_title(desktop_page: object, explorer_consumer: _ExplorerConsumer) -> None:
    """At 1440px the results panel spanned about 1,080px, putting a row's title and status about 1,000px apart."""
    page = desktop_page
    page.set_viewport_size({"width": 1440, "height": 900})
    _open_consumer(page, explorer_consumer)
    search = _load_search_index(page)
    wrap = page.locator(".bp-dag-search-wrap").bounding_box()
    search.fill("theorem")
    results = page.locator(".bp-dag-search-results")
    playwright.expect(results).to_be_visible()
    box = results.bounding_box()
    assert wrap is not None and box is not None and wrap["width"] > 760
    assert box["width"] <= 720 + 1 and abs(box["x"] - wrap["x"]) < 1


def test_global_search_jumps_to_the_smallest_context(desktop_page: object, explorer_consumer: _ExplorerConsumer) -> None:
    page = desktop_page
    _open_consumer(page, explorer_consumer)
    page.evaluate("window.__consumerDocument=document")
    search = _load_search_index(page)
    search.fill("Remote.Namespace.deepTheorem")
    result = page.locator('.bp-dag-result[data-result-id="remote/deep-theorem"]')
    playwright.expect(result.locator(".bp-dag-result-title")).to_have_text("Remote theorem")
    expected = explorer_consumer.graphs["chapter"]["palette"][explorer_consumer.records["remote/deep-theorem"]["status"]]["label"]
    playwright.expect(result.locator(".bp-dag-result-meta")).to_have_text(expected)
    playwright.expect(result).not_to_contain_text("remote/deep-theorem")
    search.fill("spectral gap")
    playwright.expect(result).to_be_visible()
    result.click()
    _consumer_selected(page, explorer_consumer, "remote/deep-theorem")
    assert page.url == explorer_consumer.route("remote/deep-theorem")
    # The map goes to the result inside its own topic.
    playwright.expect(page.locator('.bp-whole-map .pm-part.pm-focus[data-part="remote"]')).to_have_count(1)
    assert page.evaluate("document===window.__consumerDocument") is True


def test_legacy_node_hash_resolves_through_the_global_index(desktop_page: object, explorer_consumer: _ExplorerConsumer) -> None:
    page = desktop_page
    _offline(page, explorer_consumer.url)
    page.goto(explorer_consumer.url + "/dependencies/chapters/chapter.html#node=remote%2Fdeep-theorem")
    _consumer_selected(page, explorer_consumer, "remote/deep-theorem")
    assert page.url == explorer_consumer.route("remote/deep-theorem")
    # The map has arrived too, so no part file of its is loading when the page goes.
    _map_card(page, "remote/deep-theorem")
    navigations: list[str] = []
    page.on("request", lambda request: navigations.append(request.url) if request.is_navigation_request() else None)
    page.goto(explorer_consumer.url + "/dependencies/chapters/chapter.html#node=unknown%2Fitem")
    _consumer_ready(page, explorer_consumer)
    # The router loaded the whole-roadmap index before this commit, so no retry is in flight.
    playwright.expect(page.locator(".bp-dag-search")).not_to_have_attribute("aria-busy", "true")
    assert page.url.endswith("#node=unknown%2Fitem")
    # The old page, then the book page its script replaces it with.
    assert len(navigations) == 2 and "/dependencies/chapters/chapter.html" in navigations[0]
    assert "/wiki/" in navigations[1]
    # Nothing is selected, in the book or on the map, once the map has drawn.
    playwright.expect(page.locator(".bp-whole-map .pm-part").first).to_be_visible()
    playwright.expect(page.locator(".bp-dag-has-selection")).to_have_count(0)
    playwright.expect(page.locator(".bp-whole-map .pm-result.pm-selected")).to_have_count(0)


def test_paginated_search_and_arrow_navigation_restore_focus(desktop_page: object, explorer_consumer: _ExplorerConsumer) -> None:
    page = desktop_page
    _open_consumer(page, explorer_consumer, "chapter/middle")
    search = _load_search_index(page)
    search.fill("Auxiliary result")
    more = page.locator(".bp-dag-search-results .bp-dag-load-more")
    # The count after "of" is every match, not the remainder.
    playwright.expect(more).to_have_text("Show 48 more of 60")
    more.focus()
    more.press("Enter")
    playwright.expect(page.locator(".bp-dag-result").nth(12)).to_be_focused()
    playwright.expect(page.locator(".bp-dag-result")).to_have_count(60)
    page.locator(".bp-dag-result").nth(12).press("ArrowUp")
    playwright.expect(page.locator(".bp-dag-result").nth(11)).to_be_focused()


def _release(page: object, held: list[object]) -> None:
    for _ in range(100):
        if held:
            held.pop(0).continue_()
            return
        page.evaluate("0")
    raise AssertionError("the held request never arrived")


def test_a_late_search_index_keeps_focus_and_leaves_a_closed_panel_closed(desktop_page: object, explorer_consumer: _ExplorerConsumer) -> None:
    """A failed cold index may retry; only Navigation owns that fetch and the reader stays mounted."""
    page = desktop_page
    held: list[object] = []
    attempts = 0
    def late_index(route: object) -> None:
        nonlocal attempts
        attempts += 1
        if attempts == 1:
            route.fulfill(status=503, body="Deliberately unavailable initial index")
        else:
            held.append(route)
    page.route("**/dependencies/index.json", late_index)
    _open_consumer(page, explorer_consumer)
    search, results = page.locator(".bp-dag-search"), page.locator(".bp-dag-search-results")
    search.fill("Auxiliary result")
    more = results.locator(".bp-dag-load-more")
    more.focus()
    more.press("Enter")
    thirteenth = page.locator(".bp-dag-result").nth(12)
    playwright.expect(thirteenth).to_be_focused()
    selected = thirteenth.get_attribute("data-result-id")
    playwright.expect(search).to_have_attribute("aria-busy", "true")
    _release(page, held)
    playwright.expect(search).not_to_have_attribute("aria-busy", "true")
    playwright.expect(page.locator(f'.bp-dag-result[data-result-id="{selected}"]')).to_be_focused()
    page.locator(".bp-dag-browse > .bp-dag-button").focus()
    playwright.expect(results).to_be_hidden()

    attempts = 0
    page.reload()
    _consumer_ready(page, explorer_consumer)
    search.fill("Auxiliary result")
    search.press("Escape")
    playwright.expect(results).to_be_hidden()
    playwright.expect(search).to_have_attribute("aria-busy", "true")
    _release(page, held)
    playwright.expect(search).not_to_have_attribute("aria-busy", "true")
    playwright.expect(results).to_be_hidden()
    playwright.expect(page.locator(".bp-reading-body h1")).to_have_text("Dependency chapter")


def test_direct_list_view_has_current_shown_and_hidden_counts(desktop_page: object, explorer_consumer: _ExplorerConsumer) -> None:
    page = desktop_page
    _offline(page, explorer_consumer.url)
    page.goto(explorer_consumer.url + "/dependencies/chapters/chapter.html#view=list&status=fully_proved")
    _consumer_ready(page, explorer_consumer)
    playwright.expect(page.locator(".bp-dag-inventory")).to_be_visible()
    playwright.expect(page.locator(".bp-dag-inventory-summary")).to_have_text("1 statement")
    # The list holds the chapter's 63 statements: the filter shows the one fully proved and offers back the other 62.
    playwright.expect(page.locator(".bp-dag-hidden-button")).to_have_text("Show 62 filtered out")
    playwright.expect(page.locator(".bp-dag-inventory-row")).to_have_count(1)


def test_reselect_does_not_duplicate_history_and_back_restores_selection(desktop_page: object, explorer_consumer: _ExplorerConsumer) -> None:
    page = desktop_page
    _open_consumer(page, explorer_consumer)
    page.evaluate("window.__consumerDocument=document")
    initial = page.evaluate("history.length")
    _load_search_index(page).fill("Foundation")
    page.locator('.bp-dag-result[data-result-id="chapter/foundation"]').click()
    _consumer_selected(page, explorer_consumer, "chapter/foundation")
    assert page.evaluate("history.length") == initial + 1
    # Picking the selected card again on the map is not another entry.
    _map_card(page, "chapter/foundation").click()
    _paint_frame(page)
    _consumer_selected(page, explorer_consumer, "chapter/foundation")
    assert page.evaluate("history.length") == initial + 1
    _open_dependency(_reading_card(page, "chapter/foundation"), explorer_consumer, "chapter/middle").click()
    _consumer_selected(page, explorer_consumer, "chapter/middle")
    assert page.evaluate("history.length") == initial + 2
    page.go_back()
    _consumer_selected(page, explorer_consumer, "chapter/foundation")
    _map_card(page, "chapter/foundation")
    assert page.url == explorer_consumer.route("chapter/foundation")
    page.go_back()
    _consumer_ready(page, explorer_consumer)
    assert page.url == explorer_consumer.route("chapter")
    assert page.evaluate("document===window.__consumerDocument") is True


def test_hiding_the_selected_status_keeps_the_selection_and_dims_its_card(
    desktop_page: object, explorer_consumer: _ExplorerConsumer,
) -> None:
    page = desktop_page
    _open_consumer(page, explorer_consumer, "chapter/target")
    summary, popover = page.locator(".bp-dag-filter-summary"), page.locator(".bp-dag-filter-popover")
    summary.click()
    statuses = {node["status"] for node in explorer_consumer.records.values()}
    playwright.expect(popover.locator(".bp-dag-swatch")).to_have_count(len(statuses))
    popover.locator("input").first.press("Escape")
    playwright.expect(popover).to_be_hidden()
    playwright.expect(summary).to_be_focused()
    summary.click()
    page.mouse.click(2, 2)
    playwright.expect(popover).to_be_hidden()
    summary.click()
    target_status = explorer_consumer.records["chapter/target"]["status"]
    page.locator(f'.bp-dag-filter-popover input[value="{target_status}"]').uncheck()
    # The map dims the statuses the filter leaves out, so the selection stays and its card dims; since the map hides
    # nothing, the change is announced as the filter.
    host, filtered = page.locator(".bp-dag-viewer"), f"Filter: {len(statuses) - 1} of {len(statuses)} statuses"
    playwright.expect(summary).to_have_text(filtered)
    playwright.expect(host).to_have_class(re.compile(r"\bbp-dag-has-selection\b"))
    playwright.expect(host).to_have_attribute("data-map-statuses", re.compile(rf"^(?!.*\b{target_status}\b)"))
    card = page.locator('.bp-whole-map .pm-result.pm-selected[data-result="chapter/target"]')
    playwright.expect(card).to_have_class(re.compile(r"\bpm-dimmed\b"))
    playwright.expect(page.locator("p.bp-dag-sr-only[aria-live]")).to_have_text(filtered)
    assert page.url == explorer_consumer.route("chapter/target")
    playwright.expect(page.locator(".bp-reading-body")).to_contain_text("Final sentence of the complete target statement.")


def test_no_javascript_keeps_the_linked_fallback(webkit_browser: object, explorer_consumer: _ExplorerConsumer) -> None:
    with _page(webkit_browser, java_script_enabled=False) as page:
        _offline(page, explorer_consumer.url)
        page.goto(explorer_consumer.route("chapter/target"))
        source = page.locator(".bp-explorer-page > .bp-reading-source")
        playwright.expect(source).to_contain_text("Final sentence of the complete target statement.")
        playwright.expect(source.locator("h1")).to_have_text(explorer_consumer.heading("chapter/target"))
        card = source.locator('.bp-thmwrapper[data-autoform-node-id="chapter/target"]')
        playwright.expect(card.locator(".arithmatex")).to_have_count(1)
        fallback = page.locator(".bp-dag-fallback")
        playwright.expect(fallback).to_be_visible()
        download = fallback.get_by_role("link", name="Download the complete graph data")
        playwright.expect(download).to_be_visible()
        data = page.request.get(urljoin(page.url, download.get_attribute("href"))).json()
        assert data["schema"] == site_index.SEARCH_SCHEMA and len(data["nodes"]) == len(explorer_consumer.records)
        reference = _open_dependency(card, explorer_consumer, "chapter/middle")
        assert urljoin(page.url, reference.get_attribute("href")) == explorer_consumer.route("chapter/middle")
        reference.click()
        assert page.url == explorer_consumer.route("chapter/middle")
        playwright.expect(page.locator(".bp-explorer-page > .bp-reading-source h1")).to_have_text(explorer_consumer.heading("chapter/middle"))


def test_fetch_failure_restores_the_linked_fallback(desktop_page: object, explorer_consumer: _ExplorerConsumer) -> None:
    page = desktop_page
    data_url = urljoin(explorer_consumer.url + "/dependencies/index.json", explorer_consumer.records["chapter"]["data_url"])
    page.route("**" + urlsplit(data_url).path, lambda route: route.fulfill(status=404, body="Deliberately missing graph"))
    _offline(page, explorer_consumer.url)
    page.goto(explorer_consumer.route("chapter"))
    playwright.expect(page.locator(".bp-dag-error")).to_contain_text("HTTP 404")
    source = page.locator(".bp-explorer-page > .bp-reading-source")
    playwright.expect(source.locator("h1")).to_have_text("Dependency chapter")
    reference = _open_dependency(
        source.locator('.bp-thmwrapper[data-autoform-node-id="chapter/target"]'), explorer_consumer, "chapter/middle"
    )
    assert urljoin(page.url, reference.get_attribute("href")) == explorer_consumer.route("chapter/middle")
    playwright.expect(page.locator(".bp-dag-fallback")).to_be_visible()
    playwright.expect(page.locator(".bp-dag-fallback").get_by_role("link", name="Download the complete graph data")).to_be_visible()
    assert not page.locator("body").evaluate("body => body.classList.contains('bp-dag-app-page')")
    _assert_site_chrome_is_reachable(page)
    # The book's frame gave the page back, and the notice offers another try.
    playwright.expect(page.locator(".bp-book-frame")).to_have_count(0)
    playwright.expect(page.locator(".bp-dag-error").get_by_role("button", name="Try again")).to_be_visible()


def _held(page: object, pattern: str) -> list[object]:
    """Requests matching *pattern*, held until a test releases them with _release."""
    held: list[object] = []
    page.route(pattern, lambda route: held.append(route))
    return held


def _stored_panes(page: object, panes: str) -> None:
    """Store the book's panes, the JavaScript object *panes*, before each page's scripts run."""
    # Not from an open page before a goto: that page's map may still be loading, and WebKit reports a fetch a page
    # starts while a navigation replaces it as a page error ("Fetch API cannot load ... due to access control checks").
    # about:blank has no storage, and touching it there is a page error too.
    page.add_init_script(f"""if (location.protocol.startsWith("http")) {{
      localStorage.setItem("autoform:book-panes:v1:/", JSON.stringify({panes}));
    }}""")


def _frames(page: object, count: int) -> None:
    page.evaluate("count => new Promise(done => { const step = n => n ? requestAnimationFrame(() => step(n - 1)) : done(); step(count); })", count)


_HEAD_CONTROLS = (".bp-dag-breadcrumb", ".bp-dag-map-only", ".bp-dag-theme", ".bp-dag-search", ".bp-dag-outline-toggle",
                  ".bp-dag-filter-summary", ".bp-dag-browse > .bp-dag-button")


def _head(page: object, root: str) -> dict[str, object]:
    """Each head control under *root* as a reader sees it: its box and its words, or None while it is not shown."""
    return page.locator(root).evaluate("""(root, selectors) => Object.fromEntries(selectors.map(selector => {
      const node = root.querySelector(".bp-dag-head " + selector), box = node && node.getBoundingClientRect();
      return [selector, box && box.width ? [box.x, box.y, box.width, box.height, node.textContent.trim()] : null];
    }))""", list(_HEAD_CONTROLS))


def test_a_page_opens_in_the_books_layout_with_its_reading_in_place(
    desktop_page: object, explorer_consumer: _ExplorerConsumer,
) -> None:
    """Before the explorer starts, the page is already the book: Material's header is gone, the map's place says it is
    loading, and the reading sits where the explorer then keeps it."""
    page = desktop_page
    bundle = _held(page, "**/javascripts/blueprint-dag.js")
    _offline(page, explorer_consumer.url)
    # A held deferred script holds DOMContentLoaded too.
    page.goto(explorer_consumer.route("chapter"), wait_until="commit")
    frame = page.locator(".bp-book-frame")
    playwright.expect(frame).to_be_visible()
    playwright.expect(page.locator("body")).to_have_class(re.compile(r"\bbp-book\b"))
    playwright.expect(page.locator(".md-header")).to_be_hidden()
    playwright.expect(page.locator(".md-sidebar--primary")).to_be_hidden()
    source = frame.locator(".bp-reading-body > .bp-reading-source")
    playwright.expect(source.locator("h1")).to_have_text(explorer_consumer.heading("chapter"))
    playwright.expect(source.locator("script")).to_have_count(0)
    playwright.expect(frame.locator(".bp-dag-map-loading")).to_have_text("Loading the map…")
    playwright.expect(frame.locator(".bp-dag-breadcrumb [aria-current=page]")).to_have_text(explorer_consumer.heading("chapter"))
    before, head = source.bounding_box(), _head(page, ".bp-book-frame")
    _release(page, bundle)
    _consumer_ready(page, explorer_consumer)
    playwright.expect(frame).to_have_count(0)
    # The explorer's own link to its stylesheet keeps the book styled once the frame and the frame's link are gone.
    playwright.expect(page.locator("link[data-autoform-dag-style]")).to_have_count(1)
    playwright.expect(page.locator(".md-header")).to_be_hidden()
    after = page.locator(".bp-reading-body > .bp-reading-source").bounding_box()
    assert all(abs(before[key] - after[key]) <= 1 for key in ("x", "y", "width")), (before, after)
    # The head's controls stay where they were, with the same words.
    explorer = _head(page, ".bp-dag-viewer[data-graph-src]")
    assert [key for key in head if head[key]] == [key for key in explorer if explorer[key]], (head, explorer)
    for key, value in head.items():
        if value:
            assert all(abs(a - b) <= 1 for a, b in zip(value[:4], explorer[key][:4])), (key, value, explorer[key])
            assert value[4] == explorer[key][4], (key, value, explorer[key])


def _crumbs(page: object, root: str) -> list[list[object]]:
    """Each crumb of the trail under *root*: its box, its words and whether it links."""
    return page.locator(root + " .bp-dag-head .bp-dag-breadcrumb li").evaluate_all("""items => items.map(item => {
      const box = item.getBoundingClientRect();
      return [box.x, box.y, box.width, box.height, item.textContent.trim(), Boolean(item.querySelector("a"))];
    })""")


@pytest.mark.parametrize("node_id", ["remote/operators", "remote/order"])
def test_a_statements_address_first_paints_the_trail_its_first_commit_draws(
    desktop_page: object, explorer_consumer: _ExplorerConsumer, node_id: str,
) -> None:
    """On an address naming a statement, the frame shows the trail the book's first commit draws, from the same fields:
    the statement's topic linked and its title last, a formula as the book's reading label holds it, and &, < and
    quotes as written. Nothing in the head moves when the book takes over."""
    page = desktop_page
    bundle = _held(page, "**/javascripts/blueprint-dag.js")
    _offline(page, explorer_consumer.url)
    page.goto(explorer_consumer.route(node_id), wait_until="commit")
    frame = page.locator(".bp-book-frame")
    playwright.expect(frame).to_be_visible()
    crumbs = frame.locator(".bp-dag-breadcrumb li")
    playwright.expect(crumbs).to_have_count(4)
    playwright.expect(crumbs.locator("a")).to_have_count(3)
    playwright.expect(crumbs.last).to_have_attribute("aria-current", "page")
    head, trail = _head(page, ".bp-book-frame"), _crumbs(page, ".bp-book-frame")
    _release(page, bundle)
    page.locator(".bp-dag-integrated .bp-dag-stage").wait_for(state="attached")
    playwright.expect(frame).to_have_count(0)
    page.wait_for_function("document.querySelector('.bp-dag-integrated')?.getAttribute('aria-busy') !== 'true'")
    explorer = ".bp-dag-viewer[data-graph-src]"
    committed = _crumbs(page, explorer)
    assert [crumb[4:] for crumb in committed] == [crumb[4:] for crumb in trail], (trail, committed)
    for before, after in zip(trail, committed):
        assert all(abs(a - b) <= 1 for a, b in zip(before[:4], after[:4])), (before, after)
    after = _head(page, explorer)
    assert [key for key in head if head[key]] == [key for key in after if after[key]], (head, after)
    for key, value in head.items():
        if value:
            assert all(abs(a - b) <= 1 for a, b in zip(value[:4], after[key][:4])), (key, value, after[key])
            assert value[4] == after[key][4], (key, value, after[key])


def _topic_line(page: object, root: str) -> list[object] | None:
    """The "← topic" line above the reading under *root*, as a reader sees it: its box and words, or None."""
    return page.locator(root).evaluate("""root => {
      const link = root.querySelector(".bp-reading-context .bp-reading-around"), box = link && link.getBoundingClientRect();
      return box && box.width ? [box.x, box.y, box.width, box.height, link.textContent.trim()] : null;
    }""")


@pytest.mark.parametrize(("address", "trail", "line"), [
    # Without roadmap/README.md, the roadmap's page names the roadmap after Home, and a statement on it links it.
    ("wiki/index.html", [["Home", True], ["Roadmap", False]], None),
    ("wiki/index.html#top", [["Home", True], ["Roadmap", True], ["Top theorem", False]], None),
    # A topic's page says which topic it is where its address names a statement, and a section of the page is the page.
    ("wiki/algebra/index.html#main", [["Home", True], ["Algebra", True], ["Main theorem", False]], "← Algebra"),
    ("wiki/algebra/index.html#overview", [["Home", True], ["Algebra", False]], None),
    # A section inside a statement's card, or the card's anchor with a letter percent-encoded, names no statement.
    ("wiki/algebra/index.html#remarks", [["Home", True], ["Algebra", False]], None),
    ("wiki/algebra/index.html#ma%69n", [["Home", True], ["Algebra", False]], None),
    # A section of a page in a topic is that page, linking its topic.
    ("wiki/algebra/note.html#background", [["Home", True], ["Algebra", True], ["A note", False]], "← Algebra"),
], ids=["roadmap", "roadmap statement", "statement", "topic section", "card section", "encoded anchor", "note section"])
def test_the_frame_and_the_first_commit_draw_the_same_trail_and_topic_line(
    desktop_page: object, readmeless_consumer_url: str, address: str, trail: list[list[object]], line: str | None,
) -> None:
    """The frame of the first paint and the book's first commit draw the same trail and "← topic" line, in the same
    boxes: for a roadmap without its README, for an address naming a statement, a section of a topic's page or a
    section inside a statement's card, and for a section of a page in a topic. The frame keeps them once the page has
    loaded, when the browser sets CSS's :target, until the book takes over."""
    page = desktop_page
    bundle = _held(page, "**/javascripts/blueprint-dag.js")
    # The first commit waits for the catalogue, so the frame stays up once the page has loaded.
    catalogue = _held(page, "**/dependencies/index.json")
    _offline(page, readmeless_consumer_url)
    page.goto(f"{readmeless_consumer_url}/{address}", wait_until="commit")
    frame = page.locator(".bp-book-frame")
    playwright.expect(frame).to_be_visible()
    if "#" in address:
        # The address's own element, which the browser finds by its fragment, is on the page.
        playwright.expect(page.locator(f'[id="{unquote(address.split("#")[1])}"]')).to_have_count(1)
    painted, painted_line = _crumbs(page, ".bp-book-frame"), _topic_line(page, ".bp-book-frame")
    _release(page, bundle)
    # The browser sets :target once it has read the whole page, after the book's script.
    page.wait_for_function("document.readyState !== 'loading'")
    playwright.expect(frame).to_be_visible()
    loaded, loaded_line = _crumbs(page, ".bp-book-frame"), _topic_line(page, ".bp-book-frame")
    _release(page, catalogue)
    page.locator(".bp-dag-integrated .bp-dag-stage").wait_for(state="attached")
    playwright.expect(frame).to_have_count(0)
    page.wait_for_function("document.querySelector('.bp-dag-integrated')?.getAttribute('aria-busy') !== 'true'")
    explorer = ".bp-dag-viewer[data-graph-src]"
    committed, committed_line = _crumbs(page, explorer), _topic_line(page, explorer)
    assert [crumb[4:] for crumb in committed] == trail, committed
    for drawn in (painted, loaded):
        assert [crumb[4:] for crumb in drawn] == trail, drawn
        for before, after in zip(drawn, committed):
            assert all(abs(a - b) <= 1 for a, b in zip(before[:4], after[:4])), (before, after)
    lines = [found and found[4] for found in (painted_line, loaded_line, committed_line)]
    assert lines == [line] * 3, (painted_line, loaded_line, committed_line)
    if line:
        for found in (painted_line, loaded_line):
            assert all(abs(a - b) <= 1 for a, b in zip(found[:4], committed_line[:4])), (found, committed_line)


def _index_parts(page: object) -> list[object]:
    """What a reader sees of the indexed roadmap's reading: whether its child index's heading and list show, and the
    box of the heading after them."""
    return page.locator(".bp-reading-body").evaluate("""root => {
      const topics = root.querySelector("#topics"), box = root.querySelector("#notes").getBoundingClientRect();
      return [[topics, topics.nextElementSibling].map(node => node.tagName + (node.getBoundingClientRect().width ? " shown" : " hidden")),
        [box.x, box.y, box.width, box.height]];
    }""")


def test_a_child_index_stays_hidden_from_the_first_paint_through_the_books_routes(
    desktop_page: object, indexed_consumer_url: str,
) -> None:
    """A section that only lists the page's child topics is hidden in the frame of the first paint, once the page has
    loaded, and after the book's first commit, so the reading after it stays where it was painted; and again when the
    book comes back to the page. No frame drawn on the way shows it. Contents lists the topics it listed."""
    page = desktop_page
    # Each frame drawn, from the first paint on, notes the child index's heading and list wherever they show.
    page.add_init_script("""(() => {
      const seen = window.autoformIndexFrames = {frames: 0, shown: []};
      (function sample(time) {
        document.querySelectorAll("#topics").forEach(heading => {
          seen.frames++;
          [heading, heading.nextElementSibling].forEach(node => {
            if (node && node.getClientRects().length) seen.shown.push([Math.round(time), node.tagName]);
          });
        });
        requestAnimationFrame(sample);
      })(0);
    })()""")
    bundle = _held(page, "**/javascripts/blueprint-dag.js")
    catalogue = _held(page, "**/dependencies/index.json")
    _offline(page, indexed_consumer_url)
    page.goto(f"{indexed_consumer_url}/wiki/index.html", wait_until="commit")
    frame = page.locator(".bp-book-frame")
    playwright.expect(frame).to_be_visible()
    playwright.expect(page.locator(".bp-reading-body #notes")).to_be_attached()
    painted = _index_parts(page)
    _release(page, bundle)
    page.wait_for_function("document.readyState !== 'loading'")
    playwright.expect(frame).to_be_visible()
    loaded = _index_parts(page)
    framed = page.evaluate("window.autoformIndexFrames.frames")
    _release(page, catalogue)
    page.locator(".bp-dag-integrated .bp-dag-stage").wait_for(state="attached")
    playwright.expect(frame).to_have_count(0)
    page.wait_for_function("document.querySelector('.bp-dag-integrated')?.getAttribute('aria-busy') !== 'true'")
    committed = _index_parts(page)
    for parts, box in (painted, loaded, committed):
        assert parts == ["H2 hidden", "UL hidden"], (painted, loaded, committed)
        assert box[2] and all(abs(a - b) <= 1 for a, b in zip(box, committed[1])), (painted, loaded, committed)
    for node_id in ("algebra", "topology"):
        playwright.expect(page.locator(f'.bp-dag-navigation [data-navigation-node-id="{node_id}"]')).to_be_visible()
    # Frames were drawn in the frame of the first paint and after the commit, and none showed the child index.
    page.wait_for_function(f"window.autoformIndexFrames.frames > {framed}")
    seen = page.evaluate("window.autoformIndexFrames")
    assert framed and not seen["shown"], (framed, seen)
    page.locator('.bp-dag-navigation [data-navigation-node-id="algebra"]').click()
    page.wait_for_url(re.compile(r"/wiki/algebra/"))
    playwright.expect(page.locator(".bp-reading-body h1")).to_have_text("Algebra")
    page.go_back()
    playwright.expect(page.locator(".bp-reading-body h1")).to_have_text("Indexed roadmap")
    playwright.expect(page.locator(".bp-reading-body #notes")).to_be_visible()
    assert _index_parts(page)[0] == ["H2 hidden", "UL hidden"]
    assert not page.evaluate("window.autoformIndexFrames.shown")


def test_a_child_index_shows_in_the_book_until_contents_can_list_its_topics(
    desktop_page: object, indexed_consumer_url: str,
) -> None:
    """A book that starts without the index Contents lists the child topics from shows the child index, the only way
    to them on the page, and hides it once the index arrives and Contents lists them."""
    page = desktop_page
    held: list[object] = []
    attempts = 0

    def late_index(route: object) -> None:
        nonlocal attempts
        attempts += 1
        if attempts == 1:
            route.fulfill(status=503, body="Deliberately unavailable initial index")
        else:
            held.append(route)

    page.route("**/dependencies/index.json", late_index)
    _offline(page, indexed_consumer_url)
    page.goto(f"{indexed_consumer_url}/wiki/index.html")
    page.locator(".bp-dag-integrated .bp-dag-stage").wait_for(state="attached")
    playwright.expect(page.locator(".bp-book-frame")).to_have_count(0)
    page.wait_for_function("document.querySelector('.bp-dag-integrated')?.getAttribute('aria-busy') !== 'true'")
    assert _index_parts(page)[0] == ["H2 shown", "UL shown"]
    _release(page, held)
    for node_id in ("algebra", "topology"):
        playwright.expect(page.locator(f'.bp-dag-navigation [data-navigation-node-id="{node_id}"]')).to_be_visible()
    assert _index_parts(page)[0] == ["H2 hidden", "UL hidden"]


def test_the_frames_rule_and_the_books_marks_hide_the_same_child_indexes(desktop_page: object) -> None:
    """The frame's rule and the book's marks hide the same elements: a heading whose ID holds a quote, a backslash
    and an accented letter, with each of the two lists under it, and a plain one with its list, but not the section
    after them. Render publishes neither shape, but the rule and the marks take them."""
    page = desktop_page
    reading = (
        '<div class="bp-reading-source" data-reader-indexes="again&quot;\\é plain">'
        '<h2 id="again&quot;\\é">Again</h2><ul><li><a href="a/">A</a></li></ul><ul><li><a href="b/">B</a></li></ul>'
        '<h2 id="plain">Plain</h2><ol><li><a href="c/">C</a></li></ol><h2 id="notes">Notes</h2><p>Kept.</p></div>'
    )
    frame = dag_viewer.render_boot(style_href="missing.css", indexes=[('again"\\é', 2), ("plain", 1)])
    page.set_content(f"<!doctype html><body>{frame}<div class=\"bp-dag-viewer\"><article class=\"bp-reading-body\">"
                     f"{reading}</article></div></body>")
    page.locator(".bp-book-frame .bp-reading-body").evaluate("(body, html) => { body.innerHTML = html; }", reading)
    page.add_style_tag(path=str(Path(dag_viewer.__file__).with_name("assets") / "blueprint-dag.css"))
    script = (Path(dag_viewer.__file__).with_name("assets") / "blueprint-dag.js").read_text(encoding="utf-8")
    start = script.index("  function markIndexes(")
    page.evaluate("source => eval('(' + source + ')')(document.querySelector('.bp-dag-viewer:not(.bp-book-frame) "
                  ".bp-reading-source'))", script[start:script.index("\n  }\n", start) + 4])
    shown = """root => Array.from(root.querySelectorAll(".bp-reading-source > *"),
      node => node.tagName + (getComputedStyle(node).display === "none" ? " hidden" : " shown"))"""
    expected = ["H2 hidden", "UL hidden", "UL hidden", "H2 hidden", "OL hidden", "H2 shown", "P shown"]
    assert page.locator(".bp-book-frame").evaluate(shown) == expected
    assert page.locator(".bp-dag-viewer:not(.bp-book-frame)").evaluate(shown) == expected


def test_a_child_index_shows_again_where_the_page_is_given_back(desktop_page: object, indexed_consumer_url: str) -> None:
    """Without the explorer, Material's page returns with the child index the frame hid, as it always shows one."""
    page = desktop_page
    page.route("**/javascripts/blueprint-dag.js", lambda route: route.abort())
    _offline(page, indexed_consumer_url)
    page.goto(f"{indexed_consumer_url}/wiki/index.html")
    playwright.expect(page.locator(".bp-book-frame")).to_have_count(0)
    source = page.locator(".bp-explorer-page > .bp-reading-source")
    playwright.expect(source.locator("#topics")).to_be_visible()
    playwright.expect(source.locator("#topics + ul")).to_be_visible()


def test_the_books_saved_panes_lay_out_the_first_paint(desktop_page: object, explorer_consumer: _ExplorerConsumer) -> None:
    """A reader's saved widths and shut panes shape the frame of the first paint, so nothing moves when the explorer
    starts."""
    page = desktop_page
    _offline(page, explorer_consumer.url)
    _stored_panes(page, "{topicsHidden: true, reading: 0.5}")
    bundle = _held(page, "**/javascripts/blueprint-dag.js")
    page.goto(explorer_consumer.route("chapter"), wait_until="commit")
    frame = page.locator(".bp-book-frame")
    playwright.expect(frame).to_be_visible()
    playwright.expect(frame).to_have_class(re.compile(r"\bbp-dag-topics-hidden\b"))
    playwright.expect(frame.locator(".bp-dag-pane-tab-topics")).to_be_visible()
    playwright.expect(frame.locator(".bp-dag-navigation")).to_be_hidden()
    before = frame.locator(".bp-reading-pane").bounding_box()
    assert abs(before["width"] - 640) <= 2, before
    _release(page, bundle)
    _consumer_ready(page, explorer_consumer)
    playwright.expect(page.locator(".bp-dag-viewer")).to_have_class(re.compile(r"\bbp-dag-topics-hidden\b"))
    after = page.locator(".bp-reading-pane").bounding_box()
    assert all(abs(before[key] - after[key]) <= 1 for key in ("x", "y", "width", "height")), (before, after)


def test_a_map_the_reader_shut_stays_shut_in_the_first_paint(
    desktop_page: object, explorer_consumer: _ExplorerConsumer,
) -> None:
    """A map the reader shut is shut in the frame too, with its tab, so the reader keeps its width as the explorer
    starts."""
    page = desktop_page
    _offline(page, explorer_consumer.url)
    _stored_panes(page, "{mapHidden: true}")
    bundle = _held(page, "**/javascripts/blueprint-dag.js")
    page.goto(explorer_consumer.route("chapter/target"), wait_until="commit")
    frame = page.locator(".bp-book-frame")
    playwright.expect(frame).to_be_visible()
    playwright.expect(frame).to_have_class(re.compile(r"\bbp-dag-map-hidden\b"))
    playwright.expect(frame.locator(".bp-dag-pane-tab-map")).to_be_visible()
    playwright.expect(frame.locator(".bp-dag-map-loading")).to_be_hidden()
    assert frame.locator(".bp-dag-main").bounding_box()["width"] <= 1
    before = frame.locator(".bp-reading-pane").bounding_box()
    _release(page, bundle)
    _consumer_ready(page, explorer_consumer, "chapter/target")
    playwright.expect(page.locator(".bp-dag-viewer")).to_have_class(re.compile(r"\bbp-dag-map-hidden\b"))
    after = page.locator(".bp-reading-pane").bounding_box()
    assert all(abs(before[key] - after[key]) <= 1 for key in ("x", "y", "width", "height")), (before, after)


def test_a_directory_entrance_keeps_its_typeset_page_and_the_frames_scroll(
    desktop_page: object, marked_math_site_url: str, marked_math_runtime: object,
) -> None:
    """Opened at its other address (X/ for X/index.html), a chapter is the page it declares: the explorer neither fetches
    it again nor replaces its typeset reading, and the reader keeps the frame's scroll."""
    from tests.ui.test_integrated_explorer_browser import _routes

    page, base = desktop_page, marked_math_site_url
    canonical = _site_route(page, base, "topology")
    twin = canonical.removesuffix("index.html") if canonical.endswith("/index.html") else canonical + "index.html"
    _routes(page, base, marked_math_runtime, graph_client=True)
    # The first commit waits for the catalogue, so MathJax typesets the frame's reading before it.
    catalogue = _held(page, "**/dependencies/index.json")
    page.goto(twin, wait_until="commit")
    frame = page.locator(".bp-book-frame")
    playwright.expect(frame).to_be_visible()
    playwright.expect(frame.locator(".bp-reading-body > .bp-reading-source mjx-container").first).to_be_attached()
    offset = frame.locator(".bp-reading-body").evaluate("element => { element.scrollTop = 240; return element.scrollTop; }")
    assert offset > 0
    typeset, length = page.evaluate("""() => {
      window.__reading = document.querySelector('.bp-book-frame .bp-reading-body > .bp-reading-source');
      window.__typeset = Array.from(window.__reading.querySelectorAll('mjx-container'));
      return [window.__typeset.length, history.length];
    }""")
    assert typeset > 0
    requests: list[str] = []
    page.on("request", lambda request: requests.append(request.url))
    _release(page, catalogue)
    _ready_site(page)
    page.wait_for_function("document.querySelector('.bp-dag-integrated')?.getAttribute('aria-busy') !== 'true'")
    assert page.url == canonical
    assert [url for url in requests if url in (twin, canonical)] == []
    assert page.evaluate("history.length") == length
    assert page.evaluate("""() => document.querySelector('.bp-reading-body > .bp-reading-source') === window.__reading
      && window.__typeset.every(node => window.__reading.contains(node))""") is True
    assert abs(page.locator(".bp-reading-body").evaluate("element => element.scrollTop") - offset) <= 1


def test_an_overview_first_paints_its_folded_reader_and_the_map_a_reader_shut(
    desktop_page: object, overview_consumer_url: str,
) -> None:
    """A page whose reader only lists its child topics opens on the map. Its first paint already folds the reader to
    the handle and shows the map's place, though the reader shut the map, so neither moves when the explorer starts.
    A reader opened over it stays open across a reload, with the book's ×, and an address that names a section opens
    the reader, both from the first paint. Folded or open, one level-1 heading names the page to a screen reader."""
    page, base = desktop_page, overview_consumer_url
    roadmap = _site_route(page, base, "roadmap")
    headings = page.get_by_role("heading", level=1)

    def named() -> None:
        playwright.expect(headings).to_have_count(1)
        playwright.expect(headings).to_have_text("Overview roadmap")

    # The reader shut the map on another page of the site, as the book stores its panes.
    _offline(page, base)
    _stored_panes(page, "{mapHidden: true}")
    bundle = _held(page, "**/javascripts/blueprint-dag.js")
    page.goto(roadmap, wait_until="commit")
    frame = page.locator(".bp-book-frame")
    playwright.expect(frame).to_be_visible()
    playwright.expect(frame).to_have_class(re.compile(r"\bbp-dag-overview-only\b"))
    handle = frame.locator(".bp-reading-pane > .bp-dag-sheet-handle")
    playwright.expect(handle).to_be_visible()
    playwright.expect(handle).to_have_text("Overview roadmap")
    playwright.expect(frame.locator(".bp-dag-inspector-inner")).to_be_hidden()
    playwright.expect(frame.locator(".bp-dag-map-loading")).to_be_visible()
    playwright.expect(frame.locator(".bp-dag-pane-tab-map")).to_be_hidden()
    # The folded reader's article is out of the accessibility tree, so the frame's own heading names the page.
    named()
    before = [frame.locator(selector).bounding_box() for selector in (".bp-dag-main", ".bp-reading-pane > .bp-dag-sheet-handle")]
    _release(page, bundle)
    _ready_site(page)
    page.wait_for_function("document.querySelector('.bp-dag-integrated')?.getAttribute('aria-busy') !== 'true'")
    playwright.expect(frame).to_have_count(0)
    viewer = page.locator(".bp-dag-viewer")
    playwright.expect(viewer).to_have_class(re.compile(r"\bbp-dag-overview-only\b"))
    playwright.expect(viewer).not_to_have_class(re.compile(r"\bbp-dag-sheet-open\b"))
    playwright.expect(page.locator(".bp-reading-pane > .bp-dag-sheet-handle")).to_have_text("Overview roadmap")
    named()
    after = [page.locator(selector).bounding_box() for selector in (".bp-dag-main", ".bp-reading-pane > .bp-dag-sheet-handle")]
    for box, moved in zip(before, after):
        assert all(abs(box[key] - moved[key]) <= 1 for key in ("x", "y", "width", "height")), (before, after)
    # A reader opened over the overview is open again when the page reloads, from the first paint: the book reopens
    # what the page's history entry saved, and the shut map stays shut beside it. The frame gives the reader the
    # book's × and the room its title leaves for it, so neither the × nor the title moves when the explorer starts.
    page.locator(".bp-reading-pane > .bp-dag-sheet-handle").click()
    playwright.expect(viewer).to_have_class(re.compile(r"\bbp-dag-sheet-open\b"))
    page.reload(wait_until="commit")
    playwright.expect(frame).to_be_visible()
    playwright.expect(frame).to_have_class(re.compile(r"\bbp-dag-overview-only\b"))
    playwright.expect(frame).to_have_class(re.compile(r"\bbp-dag-sheet-open\b"))
    playwright.expect(frame.locator(".bp-dag-inspector-inner")).to_be_visible()
    playwright.expect(frame.locator(".bp-dag-map-loading")).to_be_hidden()
    playwright.expect(frame.locator(".bp-reading-pane > .bp-dag-sheet-handle")).to_have_text("×")
    named()
    opened = (".bp-reading-pane", ".bp-reading-pane > .bp-dag-sheet-handle", ".bp-reading-body h1")
    reading = [frame.locator(selector).first.bounding_box() for selector in opened]
    title = frame.locator(".bp-reading-body h1").first
    assert title.evaluate("element => getComputedStyle(element).paddingRight") == "32px"
    _release(page, bundle)
    explorer = page.locator(".bp-dag-viewer[data-graph-src]")
    playwright.expect(explorer.locator(".bp-reading-body > .bp-reading-source")).to_have_count(1)
    playwright.expect(frame).to_have_count(0)
    playwright.expect(explorer).to_have_class(re.compile(r"\bbp-dag-overview-only\b"))
    playwright.expect(explorer).to_have_class(re.compile(r"\bbp-dag-sheet-open\b"))
    playwright.expect(explorer.locator(".bp-reading-pane > .bp-dag-sheet-handle")).to_have_text("×")
    reopened = [explorer.locator(selector).first.bounding_box() for selector in opened]
    for box, moved in zip(reading, reopened):
        assert all(abs(box[key] - moved[key]) <= 1 for key in ("x", "y", "width", "height")), (reading, reopened)
    # The address of the page's section, loaded afresh, opens the reader in the frame, as the book opens it.
    page.goto("about:blank")
    page.goto(roadmap + "#parts", wait_until="commit")
    playwright.expect(frame).to_be_visible()
    playwright.expect(frame).not_to_have_class(re.compile(r"\bbp-dag-overview-only\b"))
    playwright.expect(frame.locator(".bp-dag-inspector-inner")).to_be_visible()
    playwright.expect(frame.locator(".bp-reading-pane > .bp-dag-sheet-handle")).to_be_hidden()
    named()
    _release(page, bundle)
    playwright.expect(explorer.locator(".bp-reading-body > .bp-reading-source")).to_have_count(1)
    playwright.expect(frame).to_have_count(0)
    # Off an overview the shut map is shut, and the reader stays open.
    playwright.expect(explorer).to_have_class(re.compile(r"\bbp-dag-map-hidden\b"))
    playwright.expect(explorer).not_to_have_class(re.compile(r"\bbp-dag-overview-only\b"))
    playwright.expect(explorer.locator(".bp-dag-inspector-inner")).to_be_visible()


def test_on_a_phone_the_page_keeps_its_article_until_the_book_opens(
    mobile_page: object, explorer_consumer: _ExplorerConsumer,
) -> None:
    """A phone's reader is a sheet the frame cannot open, so the boot script drops the frame, and Material's page keeps
    the whole article readable while the explorer loads."""
    page = mobile_page
    bundle = _held(page, "**/javascripts/blueprint-dag.js")
    _offline(page, explorer_consumer.url)
    # A held deferred script holds DOMContentLoaded too.
    page.goto(explorer_consumer.route("chapter"), wait_until="commit")
    heading = page.locator(".bp-explorer-page > .bp-reading-source h1")
    playwright.expect(heading).to_have_text(explorer_consumer.heading("chapter"))
    playwright.expect(page.locator(".bp-book-frame")).to_have_count(0)
    playwright.expect(page.locator("body")).not_to_have_class(re.compile(r"\bbp-book\b"))
    # The cover waits only for a frame, so it is gone at once rather than after its three seconds, which its content
    # shows however long the page took. Nothing else lies over the heading: a hit on the cover would land on body.
    assert page.evaluate("""() => {
      const heading = document.querySelector(".bp-explorer-page > .bp-reading-source h1"), box = heading.getBoundingClientRect();
      const hit = document.elementFromPoint(box.left + box.width / 2, box.top + box.height / 2);
      return [['none', 'normal', ''].includes(getComputedStyle(document.body, '::before').content), heading.contains(hit)];
    }""") == [True, True]
    _release(page, bundle)
    _consumer_ready(page, explorer_consumer)


def test_a_page_turned_to_a_phones_width_while_it_loads_gives_the_article_back(
    mobile_page: object, explorer_consumer: _ExplorerConsumer,
) -> None:
    """Opened wider than a phone, the page is the book's frame; turned to a phone's width before the book opens, it is
    Material's page again, with the whole article."""
    page = mobile_page
    page.set_viewport_size({"width": 844, "height": 390})
    bundle = _held(page, "**/javascripts/blueprint-dag.js")
    _offline(page, explorer_consumer.url)
    page.goto(explorer_consumer.route("chapter"), wait_until="commit")
    playwright.expect(page.locator(".bp-book-frame")).to_be_visible()
    page.set_viewport_size({"width": 390, "height": 844})
    playwright.expect(page.locator(".bp-book-frame")).to_have_count(0)
    playwright.expect(page.locator("body")).not_to_have_class(re.compile(r"\bbp-book\b"))
    heading = page.locator(".bp-explorer-page > .bp-reading-source h1")
    playwright.expect(heading).to_have_text(explorer_consumer.heading("chapter"))
    _release(page, bundle)
    _consumer_ready(page, explorer_consumer)


def test_a_bundle_that_cannot_load_gives_the_page_back(desktop_page: object, explorer_consumer: _ExplorerConsumer) -> None:
    """Without the explorer the frame goes and Material's page returns with the reading where it was."""
    page = desktop_page
    page.route("**/javascripts/blueprint-dag.js", lambda route: route.abort())
    _offline(page, explorer_consumer.url)
    page.goto(explorer_consumer.route("chapter"))
    playwright.expect(page.locator(".bp-book-frame")).to_have_count(0)
    playwright.expect(page.locator("body")).not_to_have_class(re.compile(r"\bbp-book\b"))
    # The reading is first in its container again, ahead of the explorer's host, which keeps the stylesheet.
    source = page.locator(".bp-explorer-page > .bp-reading-source:first-child")
    playwright.expect(source.locator("h1")).to_have_text(explorer_consumer.heading("chapter"))
    playwright.expect(source.locator("script")).to_have_count(0)
    playwright.expect(page.locator("link[data-autoform-dag-style]")).to_have_count(1)
    _assert_site_chrome_is_reachable(page)


def test_the_stage_says_the_map_is_loading_until_it_shows(desktop_page: object, explorer_consumer: _ExplorerConsumer) -> None:
    page = desktop_page
    data = _held(page, "**/dependencies/map/data/index.json")
    _open_consumer(page, explorer_consumer)
    notice = page.locator(".bp-dag-stage > .bp-dag-map-loading")
    playwright.expect(notice).to_have_text("Loading the map…")
    playwright.expect(notice).to_have_attribute("role", "status")
    playwright.expect(notice).to_be_visible()
    playwright.expect(page.locator(".bp-whole-map")).to_be_hidden()
    # The page asks for the index early, and WebKit's fetch() doesn't take that request over: let every request for
    # it through.
    page.unroute("**/dependencies/map/data/index.json")
    for route in data:
        route.continue_()
    playwright.expect(notice).to_have_count(0)
    playwright.expect(page.locator('.bp-whole-map .pm-part.pm-focus[data-part="chapter"]')).to_be_visible()


def test_the_map_shows_first_on_the_pages_part_and_stays_there(desktop_page: object, explorer_consumer: _ExplorerConsumer) -> None:
    """The map draws the page's place before it shows, so a reader never sees the whole project or a flight to it."""
    page = desktop_page
    page.add_init_script("""
      document.addEventListener("autoform-map-shown", event => {
        const host = event.target, focus = host.querySelector(".pm-part.pm-focus"), box = focus && focus.getBoundingClientRect();
        window.mapShown = {hidden: host.style.visibility === "hidden", focus: focus && focus.getAttribute("data-part"),
          box: box && [box.x, box.y, box.width, box.height]};
      }, true);
    """)
    _open_consumer(page, explorer_consumer)
    page.wait_for_function("Boolean(window.mapShown)")
    shown = page.evaluate("window.mapShown")
    assert shown["hidden"] is False and shown["focus"] == "chapter" and shown["box"], shown
    # Longer than a flight: what showed first is where the map stays, centred and sized as it was, though the part's
    # border may grow a pixel as it takes the focus.
    _frames(page, 60)
    box = page.locator('.bp-whole-map .pm-part.pm-focus[data-part="chapter"]').bounding_box()
    x, y, width, height = shown["box"]
    seen = (x + width / 2, y + height / 2, width)
    assert all(abs(a - b) <= 2 for a, b in zip(seen, (box["x"] + box["width"] / 2, box["y"] + box["height"] / 2, box["width"]))), (
        shown, box)


def test_a_resize_before_the_maps_first_view_still_shows_the_pages_part(
    desktop_page: object, explorer_consumer: _ExplorerConsumer,
) -> None:
    """A stage that resizes while the page's part loads waits for that part, rather than showing the whole project."""
    page = desktop_page
    page.add_init_script("""
      document.addEventListener("autoform-map-shown", event => {
        const focus = event.target.querySelector(".pm-part.pm-focus");
        window.mapShown = {focus: focus && focus.getAttribute("data-part")};
      }, true);
    """)
    held: list[object] = []
    gate = {"open": False}
    page.route("**/dependencies/map/data/parts/*.json", lambda route: route.continue_() if gate["open"] else held.append(route))
    _open_consumer(page, explorer_consumer)
    for _ in range(200):
        if held:
            break
        page.evaluate("0")
    assert held, "the page's part was never requested"
    # Narrower by a little, so the stage keeps its shape and the map refits rather than packs again.
    page.set_viewport_size({"width": 1260, "height": 900})
    _frames(page, 10)
    assert page.evaluate("window.mapShown || null") is None
    gate["open"] = True
    while held:
        held.pop(0).continue_()
    page.wait_for_function("Boolean(window.mapShown)")
    assert page.evaluate("window.mapShown") == {"focus": "chapter"}


# What the embedded map had when it first showed: the part it focused, the result it selected, and the map data files
# whose responses had arrived.
_MAP_SHOWN = """
  document.addEventListener("autoform-map-shown", event => {
    const map = event.target, focus = map.querySelector(".pm-part.pm-focus"), card = map.querySelector(".pm-result.pm-selected");
    window.mapShown = {focus: focus && focus.getAttribute("data-part"), selected: card && card.getAttribute("data-result"),
      read: performance.getEntriesByType("resource").map(entry => new URL(entry.name).pathname)
        .filter(path => path.includes("/dependencies/map/data/"))};
  }, true);
"""


def _map_requests(page: object) -> list[str]:
    """Each request the page makes for the map's data, by path, as the network sees it."""
    requests: list[str] = []
    page.on("request", lambda request: requests.append(urlsplit(request.url).path)
            if "/dependencies/map/data/" in request.url else None)
    return requests


def _map_shown(page: object) -> dict[str, object]:
    page.wait_for_function("Boolean(window.mapShown)")
    return page.evaluate("window.mapShown")


def _files(paths: object) -> set[str]:
    return {path.rsplit("/", 1)[1] for path in paths}


@pytest.mark.parametrize(("node_id", "place", "focus"), [
    ("topics/compactness", "topics/compactness", "topics/compactness"),
    ("chain/chapter-31", "chain/chapter-31", "chain/chapter-31"),
    ("topics/compactness/identity", "topics/compactness", "topics/compactness"),
    ("atlas/library", "atlas/library", "atlas"),
])
def test_a_pages_map_path_opens_the_map_without_its_search_file(
    desktop_page: object, explorer_consumer: _ExplorerConsumer, node_id: str, place: str, focus: str,
) -> None:
    """The map's first view reads the files of the chain the page names, and never the map's search file: for a
    nested part, a part in a generated group, a statement's address, and a source track the map leaves out, whose
    page opens the part around it."""
    page = desktop_page
    page.add_init_script(_MAP_SHOWN)
    requests = _map_requests(page)
    _open_consumer(page, explorer_consumer, node_id)
    shown = _map_shown(page)
    host = page.locator(".bp-dag-viewer[data-catalog-src]")
    rows = json.loads(host.get_attribute("data-map-path"))
    assert host.get_attribute("data-map-path-for") == place and rows[-1][0] == focus, rows
    if node_id.startswith("chain/"):
        # Wider than the map lets a level be, so the page's part sits in a generated group.
        assert len(rows) == 3 and "/~" in rows[1][0], rows
    assert shown["focus"] == focus and shown["selected"] == (node_id if node_id != place else None), shown
    assert _files(shown["read"]) == {"index.json", *(file for _part, file in rows)}, (shown, rows)
    _frames(page, 30)
    assert not [path for path in requests if path.endswith("/search.json")], requests


@pytest.mark.parametrize("stale", [
    "a part its parent's file lacks", "a file the map would not name", "another place's chain",
    "a chain that stops above the group the place is now in",
])
def test_a_stale_map_path_gives_way_to_the_maps_search(
    desktop_page: object, explorer_consumer: _ExplorerConsumer, stale: str,
) -> None:
    """A chain that no longer fits the map's files, as on an old page served with a newer map, gives way without a
    word: the map reads its search file and opens where it would with no chain, and the parts in view load while it
    reads it, as they do with no chain."""
    page = desktop_page
    page.add_init_script(_MAP_SHOWN)
    requests = _map_requests(page)
    searched = _held(page, "**/dependencies/map/data/search.json")
    named: set[str] = set()

    def rewrite(route: object) -> None:
        body = route.fetch().text()
        attribute = re.search(r'data-map-path="([^"]*)"', body)
        rows = json.loads(html.unescape(attribute.group(1)))
        if stale == "a part its parent's file lacks":
            rows[1][0] = "chain/~99"
        elif stale == "a file the map would not name":
            # A file the usual path never reads, so a request for it can only be the chain's.
            rows[-1][1] = "../relations.json"
        elif stale == "another place's chain":
            rows = [[part, project_map.part_file(part)] for part in ("topics", "topics/compactness")]
        else:
            # As on a page written before the place was a part: the chain stops at the part around it.
            rows = rows[:1]
        named.update(file for _part, file in rows)
        changed = 'data-map-path="' + html.escape(json.dumps(rows), quote=True) + '"'
        route.fulfill(content_type="text/html", body=body.replace(attribute.group(0), changed))

    page.route("**" + urlsplit(explorer_consumer.route("chain/chapter-31")).path, rewrite)
    _open_consumer(page, explorer_consumer, "chain/chapter-31")

    def others() -> set[str]:
        return _files(path for path in requests if "/parts/" in path) - named

    for _ in range(300):
        if searched and others():
            break
        page.evaluate("0")
    assert searched and others(), requests
    _release(page, searched)
    assert _map_shown(page)["focus"] == "chain/chapter-31"
    assert [path for path in requests if path.endswith("/search.json")], requests
    assert not [path for path in requests if path.endswith("/relations.json")], requests


@pytest.mark.parametrize(("loaded", "node_id"), [
    ("topics/compactness", "remote/deep-theorem"),
    ("topics", "topics/compactness/identity"),
])
def test_a_legacy_address_naming_another_node_reads_nothing_of_the_pages_chain(
    desktop_page: object, explorer_consumer: _ExplorerConsumer, loaded: str, node_id: str,
) -> None:
    """At a legacy #node= address naming a node off the page, elsewhere or on a page below it, the map goes the usual
    way, through its search file, without first asking for the files of the chain the loaded page names."""
    from tests.ui.test_project_map_browser import _MAP_DATA_READS

    page = desktop_page
    page.add_init_script(_MAP_SHOWN)
    page.add_init_script(_MAP_DATA_READS)
    _offline(page, explorer_consumer.url)
    page.goto(explorer_consumer.route(loaded) + "#node=" + quote(node_id, safe=""))
    _consumer_selected(page, explorer_consumer, node_id)
    assert _map_shown(page)["selected"] == node_id
    host = page.locator(".bp-dag-viewer[data-catalog-src]")
    chain = {file for _part, file in json.loads(host.get_attribute("data-map-path"))}
    reads = [path for path, _credentials in page.evaluate("window.mapDataReads")]
    searched = next((at for at, path in enumerate(reads) if path.endswith("/search.json")), None)
    assert searched is not None and not _files(reads[:searched]) & chain, (chain, reads)


def test_a_map_the_reader_shut_reads_none_of_the_pages_chain(
    desktop_page: object, explorer_consumer: _ExplorerConsumer,
) -> None:
    """A map the reader shut reads no part's file for the page's chain while it stays shut."""
    page = desktop_page
    requests = _map_requests(page)
    _stored_panes(page, "{mapHidden: true}")
    _open_consumer(page, explorer_consumer, "topics/compactness")
    playwright.expect(page.locator(".bp-dag-viewer")).to_have_class(re.compile(r"\bbp-dag-map-hidden\b"))
    # The map marks itself packed in the task that shows the page's place, after reading its index.
    page.locator(".bp-whole-map[data-pm-packed]").wait_for(state="attached")
    _frames(page, 30)
    assert not [path for path in requests if "/parts/" in path], requests


def test_the_maps_script_and_stylesheet_a_page_asks_for_early_are_each_requested_once(
    desktop_page: object, explorer_consumer: _ExplorerConsumer,
) -> None:
    """The map's script and stylesheet, which a page asks for early, are each requested once: the book and the map
    take the early requests. The index isn't counted: WebKit's memory cache gives fetch() no early request made with
    crossorigin, whose Origin header a same-origin fetch() lacks, and routing turns the HTTP cache off."""
    page = desktop_page
    page.add_init_script(_MAP_SHOWN)
    requests: list[str] = []
    page.on("request", lambda request: requests.append(urlsplit(request.url).path))
    _open_consumer(page, explorer_consumer, "topics/compactness")
    playwright.expect(page.locator('.bp-explorer-page link[rel="preload"]')).to_have_count(3)
    _map_shown(page)
    for name in ("javascripts/project-map.js", "stylesheets/project-map.css"):
        assert sum(path.endswith("/" + name) for path in requests) == 1, (name, requests)


def test_a_hinted_first_view_whose_part_fails_still_shows_and_loads(
    desktop_page: object, explorer_consumer: _ExplorerConsumer,
) -> None:
    """When the file of the part the page's chain ends in fails, the map still shows, and the parts in view load.

    The hint gives way to the usual path, which loads the parts in view while it looks for the place, as it does with
    no chain (test_a_stale_map_path_gives_way_to_the_maps_search), so which of them load before the map shows depends on
    timing; the test asks only that the map shows, having asked for the failed file, and that those parts load."""
    page = desktop_page
    page.add_init_script(_MAP_SHOWN)
    failing = project_map.part_file("topics/compactness")
    page.route(f"**/dependencies/map/data/parts/{failing}", lambda route: route.abort())
    requests = _map_requests(page)
    _open_consumer(page, explorer_consumer, "topics/compactness")
    chain = {project_map.part_file("topics"), failing}
    _map_shown(page)
    assert failing in _files(requests), requests

    def others() -> list[str]:
        return [path for path in requests if "/parts/" in path and path.rsplit("/", 1)[1] not in chain]

    for _ in range(300):
        if others():
            break
        page.evaluate("0")
    assert others(), requests


def test_a_hinted_first_view_loads_only_its_chain_until_it_arrives(
    desktop_page: object, explorer_consumer: _ExplorerConsumer,
) -> None:
    """While a hinted first view waits for its chain, the map asks for no other part's file, even with the whole project
    in view; once it has arrived, the parts that come into view load."""
    page = desktop_page
    page.add_init_script(_MAP_SHOWN)
    requests = _map_requests(page)
    chain = {project_map.part_file("topics"), project_map.part_file("topics/compactness")}
    last = _held(page, f"**/dependencies/map/data/parts/{project_map.part_file('topics/compactness')}")
    _open_consumer(page, explorer_consumer, "topics/compactness")

    def parts() -> set[str]:
        return _files(path for path in requests if "/parts/" in path)

    for _ in range(200):
        if last:
            break
        page.evaluate("0")
    _frames(page, 10)
    assert last and parts() <= chain, requests
    _release(page, last)
    assert _map_shown(page)["focus"] == "topics/compactness"
    stage = page.locator(".bp-whole-map").bounding_box()
    page.mouse.move(stage["x"] + stage["width"] / 2, stage["y"] + stage["height"] / 2)
    for _ in range(12):
        if parts() - chain:
            break
        page.keyboard.down("Control")
        page.mouse.wheel(0, 400)
        page.keyboard.up("Control")
        _frames(page, 5)
    assert parts() - chain, requests


def test_a_frame_without_its_stylesheet_leaves_the_page_as_it_was(
    desktop_page: object, explorer_consumer: _ExplorerConsumer,
) -> None:
    """A page whose explorer stylesheet fails keeps Material's page with its reading, not a hidden frame holding it."""
    page = desktop_page
    page.route("**/stylesheets/blueprint-dag.css", lambda route: route.abort())
    bundle = _held(page, "**/javascripts/blueprint-dag.js")
    _offline(page, explorer_consumer.url)
    page.goto(explorer_consumer.route("chapter"), wait_until="commit")
    playwright.expect(page.locator(".bp-book-frame")).to_have_count(0)
    playwright.expect(page.locator("body")).not_to_have_class(re.compile(r"\bbp-book\b"))
    heading = page.locator(".bp-explorer-page > .bp-reading-source:first-child h1")
    playwright.expect(heading).to_have_text(explorer_consumer.heading("chapter"))
    playwright.expect(heading).to_be_visible()
    for _ in range(100):
        if bundle:
            break
        page.evaluate("0")
    for route in bundle:
        route.abort()


def test_duplicate_script_include_mounts_one_explorer(desktop_page: object, explorer_consumer: _ExplorerConsumer) -> None:
    page = desktop_page
    def duplicate(route: object) -> None:
        body = route.fetch().text()
        body = body.replace("</body>", '<script defer src="/javascripts/blueprint-dag.js"></script></body>')
        route.fulfill(content_type="text/html", body=body)
    page.route("**" + urlsplit(explorer_consumer.route("chapter")).path, duplicate)
    _open_consumer(page, explorer_consumer)
    playwright.expect(page.locator(".bp-dag-head")).to_have_count(1)
    playwright.expect(page.locator(".bp-dag-stage")).to_have_count(1)
    playwright.expect(page.locator(".bp-reading-body > .bp-reading-source")).to_have_count(1)


def test_a_bare_graph_host_stays_a_linked_static_fallback(desktop_page: object, explorer_consumer: _ExplorerConsumer) -> None:
    page = desktop_page
    _offline(page, explorer_consumer.url)
    requests: list[str] = []
    page.on("request", lambda request: requests.append(request.url))
    page.goto(explorer_consumer.url + "/bare.html")
    fallback = page.locator(".bp-dag-fallback")
    playwright.expect(fallback).to_be_visible()
    playwright.expect(fallback.locator("li")).to_have_count(3)
    playwright.expect(page.locator(".bp-dag-stage")).to_have_count(0)
    download = fallback.get_by_role("link", name="Download the complete graph data")
    graph_url = urljoin(page.url, download.get_attribute("href"))
    assert graph_url not in requests
    assert page.request.get(graph_url).json()["schema"] == "autoform-dag-view/v2"
    fallback.get_by_role("link", name="Middle lemma", exact=True).click()
    _consumer_selected(page, explorer_consumer, "chapter/middle")


@pytest.mark.parametrize("viewport", ({"width": 390, "height": 844}, {"width": 844, "height": 390}))
def test_a_published_canvas_covers_exactly_its_stage(
    desktop_page: object, site_url: str, viewport: dict[str, int]
) -> None:
    """Site CSS once gave the canvas a 30rem floor; the map drawn in the stage fills it exactly, from a legacy alias too."""
    desktop_page.set_viewport_size(viewport)
    page = _open_site(desktop_page, site_url, "dependencies.html")
    playwright.expect(page.locator(".bp-whole-map .pm-part").first).to_be_visible()
    canvas = page.locator(".bp-whole-map .pm-stage > svg").bounding_box()
    stage = page.locator(".bp-dag-stage").bounding_box()
    assert canvas is not None and stage is not None
    assert abs(canvas["height"] - stage["height"]) < 1
    assert abs(canvas["width"] - stage["width"]) < 1


def test_the_published_landing_page_is_one_full_page_explorer_opened_by_its_hero(
    desktop_page: object, site_url: str
) -> None:
    """The landing mathematics belongs to the same full-page reading/map shell, not a second hero surface."""
    page = _open_site(desktop_page, site_url, "index.html")
    box = page.locator(".bp-dag-viewer").bounding_box()
    assert box is not None and (box["width"], box["height"]) == (1280, 900)
    playwright.expect(page.locator(".md-header")).to_be_hidden()
    playwright.expect(page.get_by_role("heading", level=1)).to_have_count(1)
    playwright.expect(page.get_by_role("heading", level=1)).to_have_text("Explorer fixture")
    playwright.expect(page.locator(".bp-reading-body .bp-hero-title")).to_have_count(1)
    current = page.locator('.bp-dag-breadcrumb li[aria-current="page"]')
    playwright.expect(current).to_have_text("Home")
    playwright.expect(current.locator("a")).to_have_count(0)
    playwright.expect(page.locator(".bp-dag-book")).to_have_count(0)
    assert page.url == site_url + "/index.html"
    _assert_hit(page, current)
    algebra = page.locator('.bp-dag-navigation-link[data-navigation-node-id="algebra"]')
    playwright.expect(algebra).to_have_attribute("href", _site_route(page, site_url, "algebra"))
    _assert_hit(page, algebra)


@pytest.mark.parametrize("scheme", ("default", "slate"))
@pytest.mark.parametrize("viewport", ({"width": 1280, "height": 900}, {"width": 390, "height": 844}))
def test_search_and_statement_rows_use_colour_marks_without_repeated_status_words(
    desktop_page: object, explorer_consumer: _ExplorerConsumer,
    scheme: str, viewport: dict[str, int],
) -> None:
    page = desktop_page
    page.set_viewport_size(viewport)
    page.emulate_media(reduced_motion="reduce")
    _open_consumer(page, explorer_consumer)
    page.evaluate("scheme => document.body.dataset.mdColorScheme = scheme", scheme)
    palette = explorer_consumer.graphs["chapter"]["palette"]

    def rgb(colour: str) -> str:
        return "rgb(" + ", ".join(str(int(colour[n:n + 2], 16)) for n in (1, 3, 5)) + ")"

    def check_mark(mark: object, status: str) -> None:
        playwright.expect(mark).to_be_visible()
        playwright.expect(mark).to_have_attribute("aria-hidden", "true")
        playwright.expect(mark).to_have_attribute("title", palette[status]["meaning"])
        colours = palette[status]["dark" if scheme == "slate" else "light"]
        assert mark.evaluate("node => getComputedStyle(node).borderTopColor") == rgb(colours["stroke"])
        # A mark is too small for a tint: a filled state's is a solid dot of its stroke, an outlined state's keeps its fill.
        inside = colours["fill" if palette[status]["light"]["fill"] == "#FFFFFF" else "stroke"]
        assert mark.evaluate("node => getComputedStyle(node).backgroundColor") == rgb(inside)

    def check_quiet_status(label: object, status: str) -> None:
        playwright.expect(label).to_have_text(palette[status]["label"])
        assert label.evaluate("node => getComputedStyle(node).clip") != "auto"
        box = label.bounding_box()
        assert box is not None and box["width"] <= 1 and box["height"] <= 1

    search = page.locator(".bp-dag-search")
    search.fill("Foundation")
    result = page.locator('.bp-dag-result[data-result-id="chapter/foundation"]')
    status = explorer_consumer.records["chapter/foundation"]["status"]
    check_mark(result.locator(".bp-dag-swatch"), status)
    check_quiet_status(result.locator(".bp-dag-result-meta"), status)
    playwright.expect(result).to_have_accessible_name(re.compile("Foundation.*" + re.escape(palette[status]["label"])))
    search.fill("")
    _browse_contents(page, "Statements in this section")
    for node_id in ("chapter/foundation", "chapter/middle", "chapter/target"):
        row = page.locator(f'.bp-dag-inventory-row[data-inventory-node-id="{node_id}"]')
        status = explorer_consumer.records[node_id]["status"]
        check_mark(row.locator(".bp-dag-inventory-title .bp-dag-swatch"), status)
        check_quiet_status(row.locator(".bp-dag-row-status"), status)
        assert palette[status]["label"] not in row.locator(".bp-dag-inventory-meta").inner_text()
        playwright.expect(row).to_have_accessible_name(re.compile(re.escape(palette[status]["label"])))
    page.locator(".bp-dag-filter-summary").click()
    playwright.expect(page.locator(".bp-dag-filter-popover")).to_contain_text(palette[status]["label"])
    page.locator(".bp-dag-filter-summary").click()
    row = page.locator('.bp-dag-inventory-row[data-inventory-node-id="chapter/middle"]')
    row.focus()
    row.press("Enter")
    _consumer_selected(page, explorer_consumer, "chapter/middle")
    mark = page.locator('.bp-reading-body .bp-thmwrapper[data-autoform-node-id="chapter/middle"] .bp-mark')
    status = explorer_consumer.records["chapter/middle"]["status"]
    playwright.expect(mark).to_have_attribute("role", "img")
    playwright.expect(mark).to_have_accessible_name(palette[status]["label"])
    playwright.expect(mark).to_have_attribute("title", palette[status]["label"])
    # A finished state ticks; one with a white fill, still to state or prove, is a ring; any other is a dot.
    ring = palette[status]["light"]["fill"].upper() == "#FFFFFF"
    assert mark.inner_text() == ("✓" if status in {"fully_proved", "mathlib"} else "○" if ring else "●")
    playwright.expect(mark.locator(".bp-mark-label")).to_have_count(0)
    # Listed again, the statement's row is tinted as selected. As this width draws the tint, each finished mark keeps
    # 3:1 on it, or dark defined its floor.
    _browse_contents(page, "Statements in this section")
    playwright.expect(row).to_have_attribute("aria-current", "true")
    behind = _backdrop(row)
    for key in ("mathlib", "fully_proved", "proved", "defined"):
        shade = palette[key]["dark" if scheme == "slate" else "light"]["stroke"]
        floor = _MARK_FLOORS.get((key, "selected statement"), 3) if scheme == "slate" else 3
        assert _contrast(shade, behind) >= floor, (key, shade, behind)


@pytest.mark.parametrize("viewport", ({"width": 1280, "height": 900}, {"width": 390, "height": 844}))
def test_a_topics_search_hit_says_beside_its_status_mark_how_much_of_it_is_fully_proved(
    desktop_page: object, explorer_consumer: _ExplorerConsumer, viewport: dict[str, int],
) -> None:
    """A topic takes its least complete statement's status, so its hit also says how much of it is fully proved (#856).

    The whole roadmap's hit shows the home page's own "Fully proved" figure, and a statement's hit shows no share.
    """
    page = desktop_page
    page.set_viewport_size(viewport)
    page.emulate_media(reduced_motion="reduce")
    _offline(page, explorer_consumer.url)
    page.goto(explorer_consumer.url + "/index.html")
    page.locator(".bp-dag-integrated .bp-dag-stage").wait_for(state="attached")
    figure = page.locator(".bp-reading-body .bp-figure").filter(has_text="Fully proved")
    value, note = (figure.locator(selector).text_content() for selector in (".bp-figure-value", ".bp-figure-note"))
    assert re.fullmatch(r"\d+%", value) and re.fullmatch(r"[\d,]+ of [\d,]+ statements", note)
    search = _load_search_index(page)
    search.fill(explorer_consumer.records["roadmap"]["title"])
    whole = page.locator('.bp-dag-result[data-result-id="roadmap"] .bp-dag-share')
    playwright.expect(whole).to_have_text(value + " fully proved")
    playwright.expect(whole).to_have_attribute("title", note + " fully proved")

    topology = explorer_consumer.records["atlas/topology"]
    assert (topology["status"], topology["fully_proved"], topology["statements"]) == ("can_prove", 59, 80)
    search.fill("Topology")
    hit = page.locator('.bp-dag-result[data-result-id="atlas/topology"]')
    mark, share = hit.locator(".bp-dag-swatch"), hit.locator(".bp-dag-share")
    playwright.expect(share).to_have_text("74% fully proved")
    playwright.expect(share).to_have_attribute("title", "59 of 80 statements fully proved")
    playwright.expect(hit).to_have_accessible_name(re.compile(r"Topology.*ready to prove.*74% fully proved"))

    def beside_its_mark() -> None:
        # Beside the mark, on the title's line, and whole: the title gives way first.
        box, beside, row = share.bounding_box(), mark.bounding_box(), hit.bounding_box()
        title = hit.locator(".bp-dag-result-title").bounding_box()
        assert box is not None and beside is not None and row is not None and title is not None
        assert title["x"] + title["width"] <= beside["x"] and title["y"] < beside["y"] + beside["height"]
        assert beside["x"] + beside["width"] <= box["x"] and box["x"] + box["width"] <= row["x"] + row["width"]
        assert abs(box["y"] + box["height"] / 2 - beside["y"] - beside["height"] / 2) < 6
        assert share.evaluate("node => node.scrollWidth <= node.clientWidth")

    beside_its_mark()
    screenshots = os.environ.get("AUTOFORM_UI_SCREENSHOT_DIR")
    if screenshots:
        Path(screenshots).mkdir(parents=True, exist_ok=True)
        page.screenshot(path=str(Path(screenshots) / f"scope-share-search-{viewport['width']}.png"))
    # However long a title, the title gives way: the share once wrapped to the next line, away from its mark.
    hit.locator(".bp-dag-result-title").evaluate("node => { node.textContent = 'A topic whose title runs on '.repeat(6); }")
    beside_its_mark()
    search.fill("Topology identity 1")
    playwright.expect(page.locator('.bp-dag-result[data-result-id="atlas/topology/item-01"]')).to_be_visible()
    playwright.expect(page.locator(".bp-dag-result .bp-dag-share")).to_have_count(0)


def test_the_line_beside_a_rows_title_takes_at_most_half_the_row(
    desktop_page: object, explorer_consumer: _ExplorerConsumer,
) -> None:
    """A scope's row under Browse leads the line beside its title with its share, before its place (#856). However long
    that line, it gives way: on a phone a long one took the whole row and left the title none."""
    page = desktop_page
    page.set_viewport_size({"width": 360, "height": 844})
    page.emulate_media(reduced_motion="reduce")
    _open_consumer(page, explorer_consumer)
    _browse_contents(page, "Statements in this section")
    row = page.locator('.bp-dag-inventory-row[data-inventory-node-id="chapter/foundation"]')
    line = row.locator(".bp-dag-inventory-meta")
    line.evaluate("node => { node.textContent = '100% fully proved · Filtration and the finite model property'; }")
    title, said, whole = row.locator(".bp-dag-inventory-title").bounding_box(), line.bounding_box(), row.bounding_box()
    assert title is not None and said is not None and whole is not None
    half = (whole["width"] - 32) / 2  # the row's 16px padding on each side
    assert said["width"] <= half + 1 and title["width"] >= half - 17  # and a 16px gap between them
    assert line.evaluate("node => node.scrollWidth > node.clientWidth"), "the line is cut short, not the title"


# None shares the module's unparametrized site rather than building a second copy of it.
@pytest.mark.parametrize(("site_url", "tracked"), [(None, True), ("tracks_lean: false", False)], indirect=["site_url"])
def test_a_project_that_tracks_no_lean_offers_no_lean_names_or_statuses(
    desktop_page: object, site_url: str, tracked: bool
) -> None:
    """A project that tracks no Lean has none to search for and no status to filter by or show; Browse rows keep their place."""
    page = _open_site(desktop_page, site_url, "index.html")
    offer = "Search titles and Lean names" if tracked else "Search titles"
    nothing = "No matching title, statement, " + ("article id, or Lean name." if tracked else "or article id.")
    search = page.locator(".bp-dag-search")
    playwright.expect(search).to_have_attribute("placeholder", offer)
    playwright.expect(search).to_have_attribute("aria-label", offer)
    search.fill("zzz")
    playwright.expect(page.locator(".bp-dag-search-results")).to_contain_text(nothing)
    search.fill("Base")
    results = page.locator(".bp-dag-result")
    playwright.expect(results.first).to_be_visible()
    playwright.expect(page.locator(".bp-dag-result-meta")).to_have_count(results.count() if tracked else 0)
    playwright.expect(results.locator(".bp-dag-swatch")).to_have_count(results.count() if tracked else 0)
    # A topic's share fully proved is Lean progress too.
    search.fill("Algebra")
    topic = page.locator('.bp-dag-result[data-result-id="algebra"]')
    playwright.expect(topic).to_be_visible()
    playwright.expect(topic.locator(".bp-dag-share")).to_have_count(1 if tracked else 0)
    search.fill("")
    if tracked:
        playwright.expect(page.locator(".bp-dag-filter-summary")).to_be_visible()
    else:
        playwright.expect(page.locator(".bp-dag-filter-summary")).to_be_hidden()
    _browse_contents(page, "All statements")
    meta = page.locator('.bp-dag-inventory-row[data-inventory-node-id="algebra/base"] .bp-dag-inventory-meta')
    playwright.expect(meta).to_be_visible()
    playwright.expect(meta).to_have_text("Algebra")
    marks = page.locator('.bp-dag-inventory-row[data-inventory-node-id="algebra/base"] .bp-dag-swatch')
    playwright.expect(marks).to_have_count(1 if tracked else 0)
    # An old link's status filter narrows the list only where the reader can see the filter and undo it.
    page.goto("about:blank")
    page.goto(f"{site_url}/index.html#view=list&status=fully_proved")
    playwright.expect(page.locator(".bp-dag-inventory")).to_be_visible()
    if tracked:
        playwright.expect(page.locator(".bp-dag-hidden-button")).to_be_visible()
    else:
        playwright.expect(page.locator(".bp-dag-hidden-button")).to_be_hidden()


def test_on_a_phone_the_landing_hero_opens_in_the_details_sheet(mobile_page: object, site_url: str) -> None:
    """A collapsed phone reader remains named; opening it reveals the same authored landing content."""
    page = _open_site(mobile_page, site_url, "index.html")
    playwright.expect(page.locator(".bp-dag-navigation")).to_be_hidden()
    handle = page.get_by_role("button", name=re.compile(r", reading$"))
    playwright.expect(handle).to_have_attribute("aria-expanded", "false")
    # The handle shows the page's title, so its name starts with it, and voice control can say what it sees.
    assert handle.get_attribute("aria-label") == handle.inner_text().strip() + ", reading"
    headings = page.get_by_role("heading", level=1)
    playwright.expect(headings).to_have_count(1)
    playwright.expect(headings).to_have_text("Explorer fixture")
    inner = page.locator(".bp-reading-pane .bp-dag-inspector-inner")
    playwright.expect(inner).to_have_attribute("inert", "")
    handle.click()
    playwright.expect(handle).to_have_attribute("aria-expanded", "true")
    assert inner.get_attribute("inert") is None and inner.get_attribute("aria-hidden") is None
    playwright.expect(page.locator(".bp-reading-body .bp-hero-title")).to_be_visible()
    playwright.expect(headings).to_have_count(1)
    playwright.expect(headings).to_have_text("Explorer fixture")
    # A second tap covers the map; a third returns to the peek.
    handle.click()
    playwright.expect(page.locator(".bp-dag-viewer")).to_have_class(re.compile(r"\bbp-dag-sheet-full\b"))
    playwright.expect(headings).to_have_count(1)
    handle.click()
    playwright.expect(handle).to_have_attribute("aria-expanded", "false")
    playwright.expect(headings).to_have_count(1)
    playwright.expect(headings).to_have_text("Explorer fixture")


def test_on_a_phone_the_status_filter_and_search_results_open_in_view(mobile_page: object, site_url: str) -> None:
    """Toolbar popovers must remain on-screen and clickable over the phone's reading pane.

    They open over the reader at half, its default; at full the toolbar steps aside for reading.
    """
    page = mobile_page
    def lengthen_the_index(route: object) -> None:
        index = route.fetch().json()
        index["nodes"] += [
            {"id": f"more/result-{n}", "kind": "node", "status": "planned", "result": True, "title": f"Result {n}", "url": None}
            for n in range(20)
        ]
        route.fulfill(json=index)
    # The shared router loads its catalog before its first graph; install the fixture before opening.
    page.route("**/dependencies/index.json", lengthen_the_index)
    _open_site(page, site_url, "dependencies/chapters/algebra.html#node=algebra%2Fresult")
    playwright.expect(page.get_by_role("button", name=re.compile(r", reading$"))).to_have_attribute(
        "aria-expanded", "true"
    )
    page.locator(".bp-dag-filter-summary").tap()
    popover = page.locator(".bp-dag-filter-popover")
    playwright.expect(popover).to_be_visible()
    box, viewport = popover.bounding_box(), page.viewport_size
    assert box is not None and viewport is not None
    assert 0 <= box["x"] and box["x"] + box["width"] <= viewport["width"]
    assert 0 <= box["y"] and box["y"] + box["height"] <= viewport["height"]
    _assert_hit(page, popover.locator("input").first)
    # At 320px the legend's 300px width ran past the screen from Filter's place; it hangs from the toolbar instead.
    page.set_viewport_size({"width": 320, "height": 640})
    playwright.expect(popover).to_be_visible()
    narrow = popover.bounding_box()
    assert narrow is not None and 0 <= narrow["x"] and narrow["x"] + narrow["width"] <= 320
    _assert_hit(page, popover.locator(".bp-dag-check-count").first)
    page.set_viewport_size({"width": viewport["width"], "height": viewport["height"]})
    # Contents follows search on screen as in the tab order, on the same row: it led the tab order from the row below search.
    assert page.locator(".bp-dag-toolbar > :is(.bp-dag-search-wrap, .bp-dag-outline-toggle)").evaluate_all(
        "items => items.map(item => item.className)") == ["bp-dag-search-wrap", "bp-dag-button bp-dag-outline-toggle"]
    topics, field = page.get_by_role("button", name="Contents", exact=True).bounding_box(), page.locator(".bp-dag-search").bounding_box()
    assert topics is not None and field is not None and topics["x"] > field["x"] + field["width"] - 1
    assert abs(topics["y"] + topics["height"] / 2 - field["y"] - field["height"] / 2) < 2
    search = _load_search_index(page)
    search.fill("Result")
    results = page.locator(".bp-dag-search-results")
    playwright.expect(results).to_be_visible()
    box = results.bounding_box()
    assert box is not None
    assert 0 <= box["x"] and box["x"] + box["width"] <= viewport["width"]
    assert box["y"] + box["height"] <= viewport["height"]
    assert box["width"] >= viewport["width"] - 24 - 1  # min(576px, 100vw - 24px)
    _assert_hit(page, page.locator(".bp-dag-result").first)
    # Where the results reach the half-open reader, they paint over it.
    assert page.evaluate(
        """() => {
          const shown = document.querySelector('.bp-dag-search-results');
          const r = shown.getBoundingClientRect();
          const p = document.querySelector('.bp-reading-pane').getBoundingClientRect();
          const top = Math.max(r.top, p.top), bottom = Math.min(r.bottom, p.bottom);
          if (bottom - top <= 2) return "no overlap";
          const x = (Math.max(r.left, p.left) + Math.min(r.right, p.right)) / 2;
          return shown.contains(document.elementFromPoint(x, (top + bottom) / 2));
        }"""
    ) is True


def test_the_rail_under_the_open_details_leaves_the_tab_order(desktop_page: object, site_url: str) -> None:
    """An explicitly closed narrow outline is absent from Tab; an open outline and wide rail remain usable."""
    page = desktop_page
    page.set_viewport_size({"width": 1000, "height": 900})
    page.emulate_media(reduced_motion="reduce")
    _open_site(page, site_url, "dependencies/chapters/algebra.html#node=algebra%2Fresult")
    outline = page.locator(".bp-dag-navigation")
    playwright.expect(outline).to_be_hidden()
    page.locator(".bp-dag-browse > .bp-dag-button").focus()
    for _ in range(8):
        page.keyboard.press("Tab")
        assert not outline.evaluate("rail => rail.contains(document.activeElement)")
    toggle = page.get_by_role("button", name="Contents", exact=True)
    toggle.click()
    playwright.expect(toggle).to_have_attribute("aria-expanded", "true")
    link = outline.locator('.bp-dag-navigation-link[data-navigation-node-id="algebra"]')
    _assert_hit(page, link)
    link.focus()
    playwright.expect(link).to_be_focused()
    toggle.click()
    playwright.expect(outline).to_be_hidden()
    page.set_viewport_size({"width": 1440, "height": 900})
    playwright.expect(outline).to_be_visible()
    link.focus()
    playwright.expect(link).to_be_focused()
    assert page.locator(".bp-reading-pane .bp-dag-inspector-inner").get_attribute("inert") is None


@pytest.mark.parametrize(
    ("path", "title"),
    (
        ("dependencies/chapters/algebra.html#node=algebra%2Fresult", "Algebra"),
        ("index.html#node=scope%3Aalgebra", "Algebra"),
    ),
)
def test_the_rail_under_the_open_details_keeps_the_page_heading(
    desktop_page: object, site_url: str, path: str, title: str
) -> None:
    """The reading page owns one authored H1 even when the topic outline is closed."""
    page = desktop_page
    page.set_viewport_size({"width": 1000, "height": 900})
    page.emulate_media(reduced_motion="reduce")
    _open_site(page, site_url, path)
    playwright.expect(page.locator(".bp-reading-pane")).to_be_visible()
    playwright.expect(page.locator(".bp-dag-navigation")).to_be_hidden()
    headings = page.get_by_role("heading", level=1)
    playwright.expect(headings).to_have_count(1)
    playwright.expect(headings).to_have_text(title)
    playwright.expect(headings).to_have_css("opacity", "1")
    assert page.locator(".bp-reading-pane .bp-dag-inspector-inner").get_attribute("inert") is None


def test_contents_start_right_of_the_open_details(desktop_page: object, site_url: str) -> None:
    """Results occupy their own pane without clipping the selected marker or lying beneath the reader."""
    page = desktop_page
    page.set_viewport_size({"width": 1000, "height": 900})
    page.emulate_media(reduced_motion="reduce")
    _offline(page, site_url)
    page.goto(f"{site_url}/dependencies/chapters/algebra.html#node=algebra%2Fresult&view=list")
    inventory = page.locator(".bp-dag-inventory")
    playwright.expect(inventory).to_be_visible()
    row = inventory.locator('.bp-dag-inventory-row[aria-current="true"]')
    playwright.expect(row).to_contain_text("Result")
    playwright.expect(inventory.locator(".bp-dag-inventory-title")).to_have_text(["Base", "Result"])
    playwright.expect(inventory.locator(".bp-dag-inventory-summary")).to_have_text("2 statements")
    reader = page.locator(".bp-reading-pane").bounding_box()
    assert reader is not None
    for item in (inventory.locator(".bp-dag-inventory-head h2"), row, row.locator(".bp-dag-inventory-title")):
        box = item.bounding_box()
        assert box is not None and box["x"] + box["width"] <= reader["x"] + 1
    _assert_hit(page, row)
    page.get_by_role("button", name="Back to map", exact=True).click()
    playwright.expect(inventory).to_be_hidden()
    _reading_card(page, "algebra/result")
    playwright.expect(page.locator(".bp-reading-pane")).to_be_visible()


def _paints_over_the_details(page: object, items: str, container: str) -> bool | None:
    """Whether the first of *items* shown in *container* over the open details is what a click there would hit.

    None means that no such item lies over the details.
    """
    return page.evaluate(
        """([items, container]) => {
          const drawer = document.querySelector(".bp-dag-inspector").getBoundingClientRect();
          const shown = document.querySelector(container).getBoundingClientRect();
          for (const item of document.querySelectorAll(items)) {
            const box = item.getBoundingClientRect();
            // The reading pane is now on the right on desktop. Probe an actual shared visible area,
            // not only the row's centre, which can be left of it while its right half overlaps.
            const left = Math.max(box.left, drawer.left, shown.left, 0);
            const right = Math.min(box.right, drawer.right, shown.right, innerWidth);
            const top = Math.max(box.top, drawer.top, shown.top, 0);
            const bottom = Math.min(box.bottom, drawer.bottom, shown.bottom, innerHeight);
            if (right - left > 2 && bottom - top > 2)
              return item.contains(document.elementFromPoint((left + right) / 2, (top + bottom) / 2));
          }
          return null;
        }""",
        [items, container],
    )


def test_the_toolbars_popovers_paint_over_the_open_details(desktop_page: object, site_url: str) -> None:
    """Real overlapping popup areas must win hit-testing over both phone and wider reading panes."""
    page = desktop_page
    page.emulate_media(reduced_motion="reduce")
    palette: dict[str, object] = {}
    def every_status(route: object) -> None:
        payload = route.fetch().json()
        palette.update(payload["palette"])
        payload["nodes"] += [
            {"id": f"more/{key}", "kind": "node", "status": key, "title": f"More {key}"}
            for key in payload["palette"]
        ]
        route.fulfill(json=payload)
    def lengthen_the_index(route: object) -> None:
        index = route.fetch().json()
        # The published palette is authoritative; read it before the router's first request.
        index["nodes"] += [
            {"id": f"more/{key}", "kind": "node", "status": key, "result": True, "title": f"More {key}", "url": None}
            for key in palette
        ]
        index["nodes"] += [
            {"id": f"more/result-{n}", "kind": "node", "status": "planned", "result": True, "title": f"Result {n}", "url": None}
            for n in range(20)
        ]
        route.fulfill(json=index)
    payload = page.request.get(f"{site_url}/dependencies/chapters/algebra.json", timeout=10_000)
    assert payload.ok
    palette.update(payload.json()["palette"])
    page.route("**/algebra.json", every_status)
    page.route("**/dependencies/index.json", lengthen_the_index)
    page.set_viewport_size({"width": 390, "height": 844})
    _open_site(page, site_url, "dependencies/chapters/algebra.html#node=algebra%2Fresult")
    _reading_card(page, "algebra/result")
    page.locator(".bp-dag-filter-summary").click()
    playwright.expect(page.locator(".bp-dag-filter-popover")).to_be_visible()
    assert _paints_over_the_details(page, ".bp-dag-check", ".bp-dag-filter-popover") is True
    page.locator(".bp-dag-filter-summary").click()
    search = _load_search_index(page)
    for width in (1000, 800):
        page.set_viewport_size({"width": width, "height": 900})
        search.fill("")
        search.fill("Result")
        playwright.expect(page.locator(".bp-dag-search-results")).to_be_visible()
        assert _paints_over_the_details(page, ".bp-dag-result", ".bp-dag-search-results") is True
        # Results read at least 576px wide whatever the box beside them, and stay on screen.
        box = page.locator(".bp-dag-search-results").bounding_box()
        assert box is not None and box["width"] >= 576 - 1 and box["x"] + box["width"] <= width + 1


def test_a_short_phones_explorer_keeps_its_sheet_handle_on_screen(mobile_page: object, site_url: str) -> None:
    """A 28rem floor, 560px under Material's root font, pushed the sheet's handle below a short window."""
    page = mobile_page
    page.set_viewport_size({"width": 390, "height": 480})
    _open_site(page, site_url, "dependencies/chapters/algebra.html")
    viewer = page.locator(".bp-dag-viewer").bounding_box()
    handle = page.locator(".bp-dag-sheet-handle").bounding_box()
    assert viewer is not None and handle is not None
    assert viewer["height"] <= 480
    assert 0 <= handle["y"] and handle["y"] + handle["height"] <= 480


def test_a_phones_chapter_explorer_gives_its_breadcrumb_a_line_of_its_own(mobile_page: object, site_url: str) -> None:
    """The textbook link and kind pill shared the crumbs' line, cutting the chapter's name and Book's target short."""
    page = _open_site(mobile_page, site_url, "dependencies/chapters/algebra.html")
    current = page.locator('.bp-dag-breadcrumb [aria-current="page"]')
    playwright.expect(current).to_have_text("Algebra")
    assert current.evaluate("element => element.scrollWidth <= element.clientWidth")
    book = page.locator(".bp-dag-breadcrumb li").first.bounding_box()
    assert book is not None and book["width"] >= 24


def test_the_explorer_draws_its_breadcrumb_once(desktop_page: object, site_url: str) -> None:
    """One persistent canonical trail replaces the former duplicate header and rail trails."""
    page = _open_site(desktop_page, site_url, "dependencies/chapters/algebra.html")
    crumbs = page.locator(".bp-dag-breadcrumb")
    playwright.expect(crumbs).to_have_count(1)
    playwright.expect(crumbs).to_be_visible()
    playwright.expect(crumbs.locator('[aria-current="page"]')).to_have_text("Algebra")
    library = page.locator(".bp-dag-book")
    playwright.expect(library).to_have_text("Home")
    playwright.expect(library).to_have_attribute("href", site_url + "/index.html")
    _assert_hit(page, library)
    for width in (1000, 390, 1280):
        page.set_viewport_size({"width": width, "height": 900 if width != 390 else 844})
        playwright.expect(crumbs).to_be_visible()
        playwright.expect(crumbs.locator('[aria-current="page"]')).to_have_text("Algebra")
        playwright.expect(page.get_by_role("heading", level=1)).to_have_count(1)
    _open_site(page, site_url, "index.html")
    playwright.expect(crumbs).to_have_count(1)
    playwright.expect(crumbs).to_be_visible()
    playwright.expect(crumbs.locator('li[aria-current="page"]')).to_have_text("Home")
    playwright.expect(page.locator(".bp-dag-book")).to_have_count(0)


_STATEMENT_PAGE = "dependencies/chapters/algebra.html#node=algebra%2Fresult"


def _widths(page: object) -> dict[str, float]:
    """Each pane's width, 0 for a hidden one, and the body's."""
    return page.evaluate("""() => Object.fromEntries([["body", ".bp-dag-body"], ["topics", ".bp-dag-navigation"],
      ["map", ".bp-dag-main"], ["reading", ".bp-reading-pane"]].map(([name, selector]) =>
      [name, document.querySelector(selector).getBoundingClientRect().width]))""")


def _drag(page: object, splitter: object, x: float) -> None:
    box = splitter.bounding_box()
    assert box is not None
    page.mouse.move(box["x"] + box["width"] / 2, box["y"] + box["height"] / 2)
    page.mouse.down()
    page.mouse.move(x, box["y"] + box["height"] / 2, steps=8)
    page.mouse.up()
    _paint_frame(page)


def _inside(page: object, inner: str, outer: str) -> bool:
    """Whether every element matching INNER lies wholly inside the first element matching OUTER."""
    return page.evaluate("""([inner, outer]) => {
      const b = document.querySelector(outer).getBoundingClientRect();
      return [...document.querySelectorAll(inner)].every(element => {
        const a = element.getBoundingClientRect();
        return a.left >= b.left - 1 && a.right <= b.right + 1 && a.top >= b.top - 1 && a.bottom <= b.bottom + 1;
      });
    }""", [inner, outer])


@pytest.mark.parametrize("side,offset", [("topics", -3), ("topics", 7), ("reading", -3), ("reading", 7)])
def test_pane_dividers_can_be_grabbed_on_both_sides_of_the_visible_border(
    desktop_page: object, site_url: str, side: str, offset: int,
) -> None:
    page = desktop_page
    page.set_viewport_size({"width": 2048, "height": 992})
    _open_site(page, site_url, _STATEMENT_PAGE)
    label = "Resize Contents" if side == "topics" else "Resize the reading pane"
    bar = page.get_by_role("separator", name=label, exact=True)
    playwright.expect(bar).to_be_visible()
    before = _widths(page)
    box = bar.bounding_box()
    assert box is not None and box["width"] >= 20
    pane = page.locator(".bp-dag-navigation" if side == "topics" else ".bp-reading-pane").bounding_box()
    assert pane is not None
    edge = pane["x"] + pane["width"] if side == "topics" else pane["x"]
    assert abs(box["x"] + box["width"] / 2 - edge) < 2
    x, y = box["x"] + box["width"] / 2 + offset, box["y"] + box["height"] / 2
    hit = "([x,y]) => document.elementFromPoint(x,y)?.closest('[role=separator]')?.getAttribute('aria-label')"
    assert page.evaluate(hit, [x, y]) == label
    # 7px into the pane on its left, where Contents' and the statement list's scrollbars run, a press is the pane's.
    assert page.evaluate(hit, [edge - 7, y]) is None
    page.mouse.move(x, y)
    page.mouse.down()
    try:
        page.mouse.move(x + (90 if side == "topics" else -90), y, steps=8)
    finally:
        page.mouse.up()
    _paint_frame(page)
    after = _widths(page)
    assert after[side] > before[side] + 50


@pytest.mark.parametrize("side", ["topics", "reading"])
def test_pane_drag_continues_if_the_browser_refuses_pointer_capture(
    desktop_page: object, site_url: str, side: str,
) -> None:
    page = _open_site(desktop_page, site_url, _STATEMENT_PAGE)
    label = "Resize Contents" if side == "topics" else "Resize the reading pane"
    bar = page.get_by_role("separator", name=label, exact=True)
    bar.evaluate("node => { node.setPointerCapture = () => { throw new DOMException('Capture refused', 'InvalidStateError'); }; }")
    before = _widths(page)
    box = bar.bounding_box()
    assert box is not None
    x, y = box["x"] + box["width"] / 2, box["y"] + box["height"] / 2
    page.mouse.move(x, y)
    page.mouse.down()
    try:
        page.mouse.move(x + (90 if side == "topics" else -90), y, steps=8)
    finally:
        page.mouse.up()
    _paint_frame(page)
    assert _widths(page)[side] > before[side] + 50
    playwright.expect(page.locator(".bp-dag-viewer")).not_to_have_class(re.compile(r"\bbp-dag-resizing\b"))


def test_the_reading_pane_drags_to_80_percent_and_keeps_that_width_on_the_next_page(desktop_page: object, site_url: str) -> None:
    """With Contents hidden the reader drags to 80% of the body; the map keeps 160px whatever changes later."""
    page = _open_site(desktop_page, site_url, _STATEMENT_PAGE)
    topics, reading = page.get_by_role("separator", name="Resize Contents"), page.get_by_role("separator", name="Resize the reading pane")
    before, body = _widths(page), page.locator(".bp-dag-body").bounding_box()
    # With Contents shown, the map keeps 160px until it would have less than 120px, and its zoom bar wraps to fit it. The
    # reader's widest is all the room beside Contents, which it takes once the map shuts.
    _drag(page, reading, body["x"] + before["topics"] + 150)
    narrow = _widths(page)
    assert narrow["reading"] == pytest.approx(before["body"] - before["topics"] - 160, abs=2)
    assert abs(int(reading.get_attribute("aria-valuenow")) - 100 * narrow["reading"] / narrow["body"]) <= 1
    assert abs(int(reading.get_attribute("aria-valuemin")) - 100 * 300 / narrow["body"]) <= 1
    assert abs(int(reading.get_attribute("aria-valuemax")) - 100 * (narrow["body"] - narrow["topics"]) / narrow["body"]) <= 1
    assert _inside(page, ".bp-whole-map .pm-tools button", ".bp-dag-main")
    # Each splitter sits in tab order beside its pane, and the map's tab, then Contents', before the map.
    assert page.evaluate("""() => document.querySelector('[aria-label="Resize Contents"]').previousElementSibling.matches('.bp-dag-navigation') &&
      document.querySelector('[aria-label="Resize the reading pane"]').nextElementSibling.matches('.bp-reading-pane') &&
      document.querySelector('.bp-dag-main > .bp-dag-pane-tab-map:first-child + .bp-dag-pane-tab-topics') !== null""")
    topics.focus()
    page.keyboard.press("Enter")
    playwright.expect(page.locator(".bp-dag-navigation")).to_be_hidden()
    playwright.expect(page.get_by_role("button", name="Show Contents")).to_be_focused()
    _drag(page, reading, body["x"] + 0.2 * body["width"])
    wide = _widths(page)
    assert wide["reading"] == pytest.approx(0.8 * wide["body"], abs=2)
    assert wide["map"] == pytest.approx(0.2 * wide["body"], abs=2)
    # The choice holds on the next page.
    _open_site(page, site_url, "dependencies/chapters/topology.html#node=topology%2Fresult")
    again = _widths(page)
    assert again["topics"] == 0 and again["reading"] == pytest.approx(wide["reading"], abs=2)
    # Contents coming back, or growing to its widest, takes from the reader and leaves the map its 160px.
    page.get_by_role("button", name="Show Contents").click()
    playwright.expect(page.locator(".bp-dag-navigation")).to_be_visible()
    playwright.expect(topics).to_be_focused()
    assert _widths(page)["map"] == pytest.approx(160, abs=2)
    page.keyboard.press("End")
    _paint_frame(page)
    widest = _widths(page)
    assert widest["topics"] == pytest.approx(480, abs=2) and widest["map"] == pytest.approx(160, abs=2)
    _assert_hit(page, topics)
    # A double-click puts the reader back at its usual width, and Delete does the same for Contents, as does a Mac's
    # delete key.
    reading.dblclick()
    topics.focus()
    page.keyboard.press("Delete")
    _paint_frame(page)
    usual = _widths(page)
    assert usual["topics"] == pytest.approx(216, abs=2)
    assert usual["reading"] == pytest.approx(max(360, 0.39 * usual["body"]), abs=2)
    page.keyboard.press("End")
    page.keyboard.press("Backspace")
    _paint_frame(page)
    assert _widths(page)["topics"] == pytest.approx(216, abs=2)
    # Home gives the reader its smallest width.
    reading.focus()
    page.keyboard.press("Home")
    _paint_frame(page)
    assert _widths(page)["reading"] == pytest.approx(300, abs=2)
    # Contents' splitter, focused when the window narrows to the drawer's layout, hands focus to the drawer's toggle.
    topics.focus()
    page.set_viewport_size({"width": 1000, "height": 800})
    playwright.expect(page.get_by_role("button", name="Contents", exact=True)).to_be_focused()


def test_a_pane_hides_from_its_splitter_or_the_map_only_button_and_its_tab_brings_it_back(
    desktop_page: object, site_url: str,
) -> None:
    page = _open_site(desktop_page, site_url, _STATEMENT_PAGE)
    reading = page.get_by_role("separator", name="Resize the reading pane")
    full = _widths(page)
    # Keys move the splitter: Left widens the reader by 16px, Shift+Left by 64.
    reading.focus()
    page.keyboard.press("ArrowLeft")
    page.keyboard.press("Shift+ArrowLeft")
    _paint_frame(page)
    assert _widths(page)["reading"] == pytest.approx(full["reading"] + 80, abs=2)
    # Dragged nearly shut, the reader hides, and the map takes its place.
    body = page.locator(".bp-dag-body").bounding_box()
    _drag(page, reading, body["x"] + body["width"] - 40)
    playwright.expect(page.locator(".bp-reading-pane")).to_be_hidden()
    show = page.get_by_role("button", name="Show the reading pane")
    playwright.expect(show).to_be_focused()
    assert _widths(page)["map"] == pytest.approx(full["body"] - full["topics"], abs=2)
    # The tab brings it back at the width it had before the drag.
    show.click()
    playwright.expect(page.locator(".bp-reading-pane")).to_be_visible()
    assert _widths(page)["reading"] == pytest.approx(full["reading"] + 80, abs=2)
    # A drag ends when the browser takes back its pointer.
    box = reading.bounding_box()
    page.mouse.move(box["x"] + box["width"] / 2, box["y"] + box["height"] / 2)
    page.mouse.down()
    viewer = page.locator(".bp-dag-viewer")
    playwright.expect(viewer).to_have_class(re.compile(r"\bbp-dag-resizing\b"))
    reading.dispatch_event("lostpointercapture")
    playwright.expect(viewer).not_to_have_class(re.compile(r"\bbp-dag-resizing\b"))
    page.mouse.up()
    # Map only hides both panes, and pressed again brings both back.
    map_only = page.get_by_role("button", name="Map only")
    map_only.click()
    playwright.expect(map_only).to_have_attribute("aria-pressed", "true")
    assert _widths(page)["map"] == pytest.approx(full["body"], abs=2)
    playwright.expect(page.get_by_role("separator")).to_have_count(0)
    map_only.click()
    playwright.expect(map_only).to_have_attribute("aria-pressed", "false")
    playwright.expect(page.locator(".bp-dag-navigation")).to_be_visible()
    playwright.expect(page.locator(".bp-reading-pane")).to_be_visible()


def test_a_reader_hidden_over_the_list_leaves_its_tab_focused_and_a_pick_then_focuses_the_map(
    desktop_page: object, site_url: str,
) -> None:
    # Hidden over the statement list, the reader leaves its tab focused beside the rows, not over them.
    page = _open_site(desktop_page, site_url, _STATEMENT_PAGE)
    _browse_contents(page, "All statements")
    page.get_by_role("separator", name="Resize the reading pane").focus()
    page.keyboard.press("Enter")
    playwright.expect(page.locator(".bp-reading-pane")).to_be_hidden()
    playwright.expect(page.get_by_role("button", name="Show the reading pane")).to_be_focused()
    assert page.evaluate("""() => { const tab = document.querySelector('.bp-dag-pane-tab-reading').getBoundingClientRect();
      return [...document.querySelectorAll('.bp-dag-inventory-row')].every(row => row.getBoundingClientRect().right <= tab.left + 1); }""")
    # With only the reader hidden, a statement picked from the list focuses the map rather than the hidden reader.
    page.locator('.bp-dag-inventory-row[data-inventory-node-id="algebra/base"]').focus()
    page.keyboard.press("Enter")
    playwright.expect(page.locator(".bp-dag-viewer")).to_have_attribute("data-map-start", "algebra/base")
    page.wait_for_function("() => document.querySelector('.bp-whole-map').contains(document.activeElement)")


def test_between_721_and_1100px_only_the_reader_resizes_and_map_only_closes_the_topics_drawer(
    desktop_page: object, site_url: str,
) -> None:
    page = desktop_page
    page.set_viewport_size({"width": 1000, "height": 800})
    # A stored preference of another shape is ignored, and replaced on the next change. The site is served from the root.
    page.add_init_script("localStorage.setItem('autoform:book-panes:v1:/', '5')")
    _open_site(page, site_url, _STATEMENT_PAGE)
    playwright.expect(page.get_by_role("separator", name="Resize Contents")).to_be_hidden()
    reading = page.get_by_role("separator", name="Resize the reading pane")
    full = _widths(page)
    # The open drawer floats over the map, so it doesn't lower the reader's limit.
    toggle = page.get_by_role("button", name="Contents", exact=True)
    toggle.click()
    playwright.expect(toggle).to_have_attribute("aria-expanded", "true")
    _drag(page, reading, page.locator(".bp-dag-body").bounding_box()["x"] + 150)
    assert _widths(page)["reading"] == pytest.approx(full["body"] - 160, abs=2)
    map_only = page.get_by_role("button", name="Map only")
    map_only.click()
    playwright.expect(map_only).to_have_attribute("aria-pressed", "true")
    playwright.expect(map_only).to_have_attribute("title", "Show the reading pane")
    playwright.expect(toggle).to_have_attribute("aria-expanded", "false")
    playwright.expect(page.locator(".bp-dag-navigation")).to_be_hidden()
    assert _widths(page)["map"] == pytest.approx(full["body"], abs=2)
    # Map only here leaves the wide layout's Contents as it was.
    page.set_viewport_size({"width": 1280, "height": 800})
    playwright.expect(page.locator(".bp-dag-navigation")).to_be_visible()


def test_a_width_no_drag_could_give_is_dropped_and_a_reader_saved_too_wide_leaves_the_map_160px(
    desktop_page: object, site_url: str,
) -> None:
    """A reader saved on a wider screen leaves the map its 160px in each layout with a reader, Contents shown or not.

    The choice is this site's: another site on the host hid its Contents, which stay shown here.
    """
    page = desktop_page
    page.add_init_script("""localStorage.setItem('autoform:book-panes:v1:/', JSON.stringify({topics: -50, reading: 0.94}));
      localStorage.setItem('autoform:book-panes:v1:/other-book/', JSON.stringify({topicsHidden: true}))""")
    _open_site(page, site_url, _STATEMENT_PAGE)
    shown = _widths(page)
    assert shown["topics"] == pytest.approx(216, abs=2) and shown["map"] == pytest.approx(160, abs=2)
    page.get_by_role("separator", name="Resize Contents").focus()
    page.keyboard.press("Enter")
    playwright.expect(page.locator(".bp-dag-navigation")).to_be_hidden()
    assert _widths(page)["map"] == pytest.approx(160, abs=2)
    page.set_viewport_size({"width": 1000, "height": 800})
    playwright.expect(page.get_by_role("separator", name="Resize Contents")).to_be_hidden()
    assert _widths(page)["map"] == pytest.approx(160, abs=2)


def test_without_the_map_a_statement_picked_with_the_reader_hidden_focuses_the_filter(
    desktop_page: object, site_url: str,
) -> None:
    page = _offline(desktop_page, site_url)
    page.route("**/javascripts/project-map.js", lambda route: route.abort())
    page.goto(f"{site_url}/{_STATEMENT_PAGE}")
    playwright.expect(page.locator(".bp-dag-stage > .bp-dag-map-unavailable")).to_have_count(1)
    playwright.expect(page.locator(".bp-reading-body > .bp-reading-source")).to_have_count(1)
    page.get_by_role("separator", name="Resize the reading pane").focus()
    page.keyboard.press("Enter")
    playwright.expect(page.locator(".bp-reading-pane")).to_be_hidden()
    _browse_contents(page, "All statements")
    page.locator('.bp-dag-inventory-row[data-inventory-node-id="algebra/base"]').focus()
    page.keyboard.press("Enter")
    playwright.expect(page.locator(".bp-dag-filter-summary")).to_be_focused()


def test_a_touch_screen_gets_24px_splitters_on_the_panes_edges(webkit_browser: object, site_url: str) -> None:
    with _page(webkit_browser, viewport={"width": 1280, "height": 800}, has_touch=True) as page:
        _open_site(page, site_url, _STATEMENT_PAGE)
        # A finger reaches each toolbar control: the search field itself is 44px tall, not only the box around it.
        for control in (".bp-dag-search", ".bp-dag-filter-summary", ".bp-dag-browse > .bp-dag-button"):
            box = page.locator(control).bounding_box()
            assert box is not None and box["height"] >= 44, (control, box)
        for name, edge in (("Resize Contents", "right"), ("Resize the reading pane", "left")):
            splitter = page.get_by_role("separator", name=name)
            box = splitter.bounding_box()
            pane = page.locator(".bp-dag-navigation" if edge == "right" else ".bp-reading-pane").bounding_box()
            assert box["width"] == pytest.approx(24, abs=0.5), name
            assert box["x"] + box["width"] / 2 == pytest.approx(pane["x"] + (pane["width"] if edge == "right" else 0), abs=1), name
        # The edge moves as far as the pointer does, though pressed 8px off the splitter's middle.
        topics = page.get_by_role("separator", name="Resize Contents").bounding_box()
        start = _widths(page)
        page.mouse.move(topics["x"] + topics["width"] / 2 + 8, topics["y"] + topics["height"] / 2)
        page.mouse.down()
        page.mouse.move(topics["x"] + topics["width"] / 2 + 48, topics["y"] + topics["height"] / 2, steps=8)
        page.mouse.up()
        _paint_frame(page)
        assert _widths(page)["topics"] == pytest.approx(start["topics"] + 40, abs=2)
        # It still drags: the reader to its widest beside the map leaves the map 160px.
        before, body = _widths(page), page.locator(".bp-dag-body").bounding_box()
        _drag(page, page.get_by_role("separator", name="Resize the reading pane"), body["x"] + before["topics"] + 150)
        assert _widths(page)["reading"] == pytest.approx(before["body"] - before["topics"] - 160, abs=2)
        # Shut, Contents and the map leave their tabs over the reader's edge, above the 24px splitter, so a finger reaches them.
        page.get_by_role("separator", name="Resize Contents").focus()
        page.keyboard.press("Enter")
        page.get_by_role("separator", name="Resize the reading pane").focus()
        page.keyboard.press("End")
        _paint_frame(page)
        for tab in (".bp-dag-pane-tab-topics", ".bp-dag-pane-tab-map"):
            box = page.locator(tab).bounding_box()
            middle = [box["x"] + box["width"] / 2, box["y"] + box["height"] / 2]
            assert page.evaluate("([x, y, tab]) => document.elementFromPoint(x, y).matches(tab)", [*middle, tab]), tab
        page.touchscreen.tap(*middle)
        _paint_frame(page)
        assert _widths(page)["map"] > 0


@pytest.mark.parametrize("site_url", [None, "tracks_lean: false"], indirect=True)
def test_a_page_opened_with_the_reader_hidden_leaves_focus_where_it_was(desktop_page: object, site_url: str) -> None:
    """Opening a page focuses nothing in its place: neither the filter nor search takes the focus the map would."""
    page = desktop_page
    page.add_init_script("localStorage.setItem('autoform:book-panes:v1:/', JSON.stringify({readingHidden: true}))")
    _open_site(page, site_url, _STATEMENT_PAGE)
    playwright.expect(page.locator(".bp-reading-pane")).to_be_hidden()
    page.wait_for_function("() => document.querySelector('.bp-whole-map svg[tabindex=\"0\"]')")
    _paint_frame(page)
    assert page.evaluate("() => !document.activeElement.matches('.bp-dag-filter-summary, .bp-dag-search')")


@pytest.mark.parametrize("reader", ["shown", "hidden"])
def test_a_statement_picked_on_the_map_leaves_a_focus_the_reader_moves_while_its_formulas_set(
    desktop_page: object, site_url: str, reader: str,
) -> None:
    """A statement picked on the map waits for the reading's formulas, then focuses the statement's heading, or the map
    where the reader is hidden. Moved on during that wait, as a keyboard reader tabbing on moves it, focus was taken
    back."""
    page = desktop_page
    if reader == "hidden":
        page.add_init_script("localStorage.setItem('autoform:book-panes:v1:/', JSON.stringify({readingHidden: true}))")
    _open_site(page, site_url, "dependencies/chapters/algebra.html")
    map_host = page.locator(".bp-whole-map")
    playwright.expect(map_host.locator('.pm-part.pm-focus[data-part="algebra"]')).to_have_count(1)
    page.wait_for_function("document.querySelector('.bp-dag-integrated')?.getAttribute('aria-busy') !== 'true'")
    # The reading's formulas set only when the test lets them.
    page.evaluate("""() => { window.__held = [];
      const hold = () => new Promise(set => window.__held.push(set));
      window.AutoformMath = Object.assign(window.AutoformMath || {}, {refresh: hold}); }""")
    map_host.locator('.pm-result[data-result="algebra/base"]').click()
    playwright.expect(page.locator(".bp-dag-viewer")).to_have_attribute("data-map-start", "algebra/base")
    search = page.locator(".bp-dag-search")
    search.focus()
    page.evaluate("() => window.__held.splice(0).forEach(set => set(true))")
    # Once they have set, Base is the current reading, and focus stays in the search box.
    current = page.locator('.bp-reading-body .bp-reading-current[data-autoform-node-id="algebra/base"]')
    playwright.expect(current).to_have_count(1)
    _paint_frame(page)
    playwright.expect(search).to_be_focused()


@pytest.mark.parametrize("reader", ["waits", "moves"])
def test_a_statement_picked_from_the_list_with_the_map_shut_gives_focus_to_its_heading(
    desktop_page: object, site_url: str, reader: str,
) -> None:
    """With the map shut by the reader's choice, a statement picked from the list opens with the map shut again, and the
    panes hand focus from the list's row to the map's tab before the reading's formulas set. That hand-off is the
    explorer's, not the reader's, so the statement's heading still takes focus; a move the reader makes after it is
    kept."""
    page = _open_site(desktop_page, site_url, _STATEMENT_PAGE)
    # End on the reader's splitter shuts the map, which the panes remember.
    page.get_by_role("separator", name="Resize the reading pane").focus()
    page.keyboard.press("End")
    map_tab = page.get_by_role("button", name="Show the map")
    playwright.expect(map_tab).to_be_visible()
    _browse_contents(page, "Statements in this section")
    row = page.locator('.bp-dag-inventory-row[data-inventory-node-id="algebra/base"]')
    row.focus()
    playwright.expect(row).to_be_focused()
    # The reading's formulas set only when the test lets them.
    page.evaluate("""() => { window.__held = [];
      const hold = () => new Promise(set => window.__held.push(set));
      window.AutoformMath = Object.assign(window.AutoformMath || {}, {refresh: hold}); }""")
    page.keyboard.press("Enter")
    playwright.expect(page.locator(".bp-dag-viewer")).to_have_attribute("data-map-start", "algebra/base")
    playwright.expect(map_tab).to_be_focused()
    search = page.locator(".bp-dag-search")
    if reader == "moves":
        search.focus()
    page.evaluate("() => window.__held.splice(0).forEach(set => set(true))")
    current = page.locator('.bp-reading-body .bp-reading-current[data-autoform-node-id="algebra/base"]')
    playwright.expect(current).to_have_count(1)
    _paint_frame(page)
    playwright.expect(search if reader == "moves" else current.locator(".bp-thmheading")).to_be_focused()


def test_topics_drags_wider_and_dragged_shut_comes_back_at_that_width(desktop_page: object, site_url: str) -> None:
    page = _open_site(desktop_page, site_url, _STATEMENT_PAGE)
    topics = page.get_by_role("separator", name="Resize Contents")
    start = _widths(page)
    body = page.locator(".bp-dag-body").bounding_box()
    _drag(page, topics, body["x"] + start["topics"] + 40)
    wider = _widths(page)
    assert wider["topics"] == pytest.approx(start["topics"] + 40, abs=3)
    _drag(page, topics, body["x"] + 40)
    playwright.expect(page.locator(".bp-dag-navigation")).to_be_hidden()
    show = page.get_by_role("button", name="Show Contents")
    playwright.expect(show).to_be_focused()
    show.click()
    _paint_frame(page)
    assert _widths(page)["topics"] == pytest.approx(wider["topics"], abs=2)


def test_a_stored_width_that_is_not_a_number_is_dropped(desktop_page: object, site_url: str) -> None:
    page = desktop_page
    page.add_init_script("localStorage.setItem('autoform:book-panes:v1:/', JSON.stringify({topics: 'wide', reading: 'x'}))")
    _open_site(page, site_url, _STATEMENT_PAGE)
    widths = _widths(page)
    assert widths["topics"] == pytest.approx(216, abs=2)
    assert widths["reading"] == pytest.approx(max(360, 0.39 * widths["body"]), abs=2)


def test_forced_colours_keep_the_splitter_line_and_map_onlys_pressed_look(desktop_page: object, site_url: str) -> None:
    page = _open_site(desktop_page, site_url, _STATEMENT_PAGE)
    page.emulate_media(forced_colors="active")
    system = page.evaluate("""() => Object.fromEntries(['Highlight', 'GrayText'].map(name => {
      const probe = document.createElement('div'); probe.style.background = name; document.body.append(probe);
      const colour = getComputedStyle(probe).backgroundColor; probe.remove(); return [name, colour]; }))""")
    highlight = system["Highlight"]
    # The grip in the middle of each splitter stays drawn, whole, in the system's grey.
    grip = page.get_by_role("separator", name="Resize Contents").evaluate("""splitter => {
      const grip = getComputedStyle(splitter, '::before');
      return [grip.display, grip.opacity, grip.backgroundColor]; }""")
    assert grip == ["block", "1", system["GrayText"]]
    page.get_by_role("separator", name="Resize the reading pane").hover()
    page.wait_for_function("""colour => getComputedStyle(document.querySelector('[aria-label="Resize the reading pane"]'), '::after')
      .backgroundColor === colour""", arg=highlight, timeout=5_000)
    map_only = page.get_by_role("button", name="Map only")
    map_only.click()
    playwright.expect(map_only).to_have_attribute("aria-pressed", "true")
    # A 2px border in the system's highlight marks it pressed, and its reach stays 44px.
    pressed = """button => [getComputedStyle(button).borderTopWidth, getComputedStyle(button).borderTopColor,
      getComputedStyle(button, '::after').top]"""
    assert map_only.evaluate(pressed) == ["2px", highlight, "-8px"]


def _still(card: object, start: dict[str, float]) -> None:
    now = card.bounding_box()
    assert now is not None and abs(now["x"] - start["x"]) <= 1 and abs(now["y"] - start["y"]) <= 1, (start, now)


def test_a_reader_drag_keeps_the_map_where_it_is_on_the_page_and_holds_the_selected_card_when_let_go(
    desktop_page: object, site_url: str,
) -> None:
    """The map's content slid at half the pointer's speed while the reader was dragged, then flew to the page's place when
    let go."""
    page = _open_site(desktop_page, site_url, _STATEMENT_PAGE)
    page.get_by_role("separator", name="Resize Contents").focus()
    page.keyboard.press("Enter")
    _paint_frame(page)
    stage = page.locator(".bp-dag-stage")
    portrait = stage.bounding_box()
    assert portrait is not None and portrait["width"] < portrait["height"]
    map_host = page.locator(".bp-whole-map")
    playwright.expect(map_host).to_have_attribute("data-pm-packed", "portrait")
    card = _map_card(page, "algebra/result")
    start, body = card.bounding_box(), page.locator(".bp-dag-body").bounding_box()
    grip = page.get_by_role("separator", name="Resize the reading pane").bounding_box()
    assert start is not None and body is not None and grip is not None
    y = grip["y"] + grip["height"] / 2
    page.mouse.move(grip["x"] + grip["width"] / 2, y)
    page.mouse.down()
    try:
        # Each step of a drag that turns the stage from portrait to landscape leaves the card where it was on the page.
        for x in (grip["x"] + 80, grip["x"] + 200):
            page.mouse.move(x, y, steps=4)
            _paint_frame(page)
            _still(card, start)
        # The last step and the release come in one frame, so the stage's last resize reaches the map after the drag ends.
        page.evaluate("""([x, y]) => { const bar = document.querySelector('[aria-label="Resize the reading pane"]');
          for (const type of ['pointermove', 'pointerup']) bar.dispatchEvent(new PointerEvent(type, {clientX: x, clientY: y})); }""",
            [body["x"] + body["width"] - 300, y])
    finally:
        page.mouse.up()
    landscape = stage.bounding_box()
    assert landscape is not None and landscape["width"] > landscape["height"]
    # Let go, the map repacks for the stage's new shape at once, and the selected card stays where it was on the page, as
    # wide as it was.
    assert map_host.get_attribute("data-pm-packed") == "landscape"
    for _ in range(4):
        page.wait_for_timeout(250)
        _paint_frame(page)
        _still(card, start)
        assert card.bounding_box()["width"] == pytest.approx(start["width"], abs=1)


def _shut_contents(page: object) -> None:
    page.get_by_role("separator", name="Resize Contents").focus()
    page.keyboard.press("Enter")
    _paint_frame(page)


def _boxes(nodes: object) -> list[float]:
    """Each node's left, top, width and height on the page, end to end, for one tolerance over all of them."""
    return nodes.evaluate_all("nodes => nodes.flatMap(node => { const b = node.getBoundingClientRect(); return [b.left, b.top, b.width, b.height]; })")


def _boxes_of(nodes: object, key: str = "result") -> dict[str, list[float]]:
    """Each node's left, top, width and height on the page, by the result (or part) its group stands for."""
    return dict(nodes.evaluate_all("""(nodes, key) => nodes.map(node => { const b = node.getBoundingClientRect();
      return [node.parentNode.dataset[key], [b.left, b.top, b.width, b.height]]; })""", key))


def _nearest(boxes: dict[str, list[float]], page: object) -> str:
    """The card (or part) nearest the middle of the map's stage."""
    stage = page.locator(".bp-whole-map .pm-stage > svg").bounding_box()
    assert stage is not None
    x, y = stage["x"] + stage["width"] / 2, stage["y"] + stage["height"] / 2
    return min(boxes, key=lambda key: max(boxes[key][0] - x, 0, x - boxes[key][0] - boxes[key][2]) ** 2
               + max(boxes[key][1] - y, 0, y - boxes[key][1] - boxes[key][3]) ** 2)


def _pick_topology_on_the_whole_project(page: object, site_url: str) -> dict[str, float]:
    """Topology picked with one click on the whole project, at 1280 by 700; its box on the page before the click."""
    page.set_viewport_size({"width": 1280, "height": 700})
    _open_site(page, site_url, _STATEMENT_PAGE)
    page.locator(".bp-whole-map").get_by_role("button", name="Whole project").click()
    page.wait_for_timeout(800)
    box = page.locator('.bp-whole-map .pm-part[data-part="topology"] > rect:first-child').bounding_box()
    assert box is not None
    page.mouse.click(box["x"] + 12, box["y"] + 8)
    playwright.expect(page.locator('.bp-whole-map .pm-part.pm-picked[data-part="topology"]')).to_have_count(1)
    return box


def _widen_the_map(page: object) -> None:
    """The reader dragged to 300px from the body's right edge, which turns a portrait stage to landscape."""
    body = page.locator(".bp-dag-body").bounding_box()
    assert body is not None
    _drag(page, page.get_by_role("separator", name="Resize the reading pane"), body["x"] + body["width"] - 300)
    playwright.expect(page.locator(".bp-whole-map")).to_have_attribute("data-pm-packed", "landscape")


def _without_relations(page: object) -> None:
    """A click on a card opens its local graph. Without the map's relations file it selects the statement instead, as
    before local graphs, so the map's rules for a statement selected on it can be reached with a click."""
    page.route("**/dependencies/map/data/relations.json", lambda route: route.fulfill(status=404, body=""))


def _landscape_statement_page(page: object, site_url: str) -> dict[str, float]:
    """The statement page with Contents shut, opened again after a narrow reader, so its map opens on a landscape stage;
    the selected card's box on the page."""
    _open_site(page, site_url, _STATEMENT_PAGE)
    _shut_contents(page)
    body = page.locator(".bp-dag-body").bounding_box()
    assert body is not None
    _drag(page, page.get_by_role("separator", name="Resize the reading pane"), body["x"] + body["width"] - 300)
    page.reload()
    _ready_site(page)
    playwright.expect(page.locator(".bp-whole-map")).to_have_attribute("data-pm-packed", "landscape")
    start = _map_card(page, "algebra/result").bounding_box()
    assert start is not None
    return start


def test_a_drag_that_turns_the_stage_across_the_selected_card_shows_the_card_whole_when_let_go(
    desktop_page: object, site_url: str,
) -> None:
    """The card kept its corner, so a drag that narrowed the stage across it left a sliver of it on the stage."""
    page = desktop_page
    start = _landscape_statement_page(page, site_url)
    # The map's canvas, the stage it measures and draws in.
    map_host, stage = page.locator(".bp-whole-map"), page.locator(".bp-whole-map .pm-stage > svg")
    card, grip = _map_card(page, "algebra/result"), page.get_by_role("separator", name="Resize the reading pane").bounding_box()
    assert grip is not None
    y = grip["y"] + grip["height"] / 2
    page.mouse.move(grip["x"] + grip["width"] / 2, y)
    page.mouse.down()
    try:
        # One step takes the stage's edge across the card's middle: the card was in view as the drag began, and is not
        # once the stage has taken that step.
        page.mouse.move(start["x"] + start["width"] * 0.3, y, steps=1)
        _paint_frame(page)
        narrow = stage.bounding_box()
        assert narrow is not None and start["x"] + 20 < narrow["x"] + narrow["width"] < start["x"] + start["width"] / 2
        _still(card, start)
    finally:
        page.mouse.up()
    _paint_frame(page)
    playwright.expect(map_host).to_have_attribute("data-pm-packed", "portrait")
    # Let go, the card shows whole, its outline too, as wide as it was, moved left only as far as that takes.
    now, narrow = card.bounding_box(), stage.bounding_box()
    assert now is not None and narrow is not None and now["width"] == pytest.approx(start["width"], abs=1)
    # 8px clear of the edge; the selected card's 2.5px outline reaches 1.25px past its box.
    assert now["x"] + now["width"] == pytest.approx(narrow["x"] + narrow["width"] - 8 + 1.25, abs=1.5), (now, narrow)
    assert now["y"] == pytest.approx(start["y"], abs=1)
    for _ in range(3):
        page.wait_for_timeout(250)
        _paint_frame(page)
        _still(card, now)


def test_a_drag_that_turns_the_stage_keeps_an_open_local_graph_where_it_is(desktop_page: object, site_url: str) -> None:
    """The turn placed the map's camera while a local graph was open, so the graph's cards jumped from their places."""
    page = _open_site(desktop_page, site_url, "dependencies/chapters/algebra.html")
    _shut_contents(page)
    map_host = page.locator(".bp-whole-map")
    local = map_host.locator(".pm-local")
    playwright.expect(map_host.locator('.pm-part.pm-focus[data-part="algebra"]')).to_have_count(1)
    playwright.expect(map_host).to_have_attribute("data-pm-packed", "portrait")
    map_host.locator('.pm-result[data-result="algebra/result"]').click()
    page.wait_for_url(_site_route(page, site_url, "algebra/result"))
    playwright.expect(local).to_be_visible()
    # While the graph is open, the map draws only the graph's cards, once they have flown to their places.
    playwright.expect(map_host.locator(".pm-flying > *")).to_have_count(0)
    cards = map_host.locator(".pm-result > rect:first-child")
    _paint_frame(page)
    before = _boxes(cards)
    assert before
    _widen_the_map(page)
    # Let go, the graph is where it was: its cards keep their places and their sizes.
    playwright.expect(local).to_be_visible()
    assert _boxes(cards) == pytest.approx(before, abs=1), (before, _boxes(cards))
    # Back to the map, it shows the chapter, packed for the stage the drag left.
    map_host.locator(".pm-local-close").click()
    playwright.expect(local).to_be_hidden()
    playwright.expect(map_host.locator('.pm-part.pm-focus[data-part="algebra"]')).to_have_count(1)
    playwright.expect(map_host).to_have_attribute("data-pm-packed", "landscape")


def test_a_drag_that_turns_the_stage_on_a_parts_page_fits_the_part_again_as_its_page_does(
    desktop_page: object, site_url: str,
) -> None:
    """Keeping the part's width on the page would shrink its cards, or grow them off the stage, as the packing reshapes it."""
    page = _open_site(desktop_page, site_url, "dependencies/chapters/algebra.html")
    _shut_contents(page)
    map_host = page.locator(".bp-whole-map")
    cards = page.locator('.bp-whole-map .pm-result[data-result^="algebra/"] > rect:first-child')
    reading = page.get_by_role("separator", name="Resize the reading pane")
    body = page.locator(".bp-dag-body").bounding_box()
    assert body is not None
    playwright.expect(map_host).to_have_attribute("data-pm-packed", "portrait")
    playwright.expect(cards).to_have_count(2)
    # Fitted to the stage, the part's cards have the size cards are drawn at.
    assert _boxes(cards)[2::4] + _boxes(cards)[3::4] == pytest.approx([200, 200, 64, 64], abs=1)
    wide, narrow, views = body["x"] + body["width"] - 300, body["x"] + body["width"] - 760, []
    for x, shape in ((wide, "landscape"), (narrow, "portrait"), (wide, "landscape")):
        _drag(page, reading, x)
        playwright.expect(map_host).to_have_attribute("data-pm-packed", shape)
        held = _boxes(cards)
        assert held[2::4] + held[3::4] == pytest.approx([200, 200, 64, 64], abs=1)
        assert _inside(page, '.bp-whole-map .pm-result[data-result^="algebra/"] > rect:first-child', ".bp-dag-stage")
        for _ in range(3):
            page.wait_for_timeout(250)
            assert _boxes(cards) == pytest.approx(held, abs=1)
        views.append(held)
    # Every turn fits it again, not just the first: back at the first widths, it is drawn as it was then.
    assert views[2] == pytest.approx(views[0], abs=1)
    # It is the page's own view of its part: the page opened again at these widths shows the same.
    page.reload()
    _ready_site(page)
    playwright.expect(page.locator('.bp-whole-map .pm-part.pm-focus[data-part="algebra"]')).to_have_count(1)
    playwright.expect(cards).to_have_count(2)
    _paint_frame(page)
    assert _boxes(cards) == pytest.approx(views[0], abs=1)


def test_a_drag_that_turns_the_stage_keeps_the_scale_of_the_part_the_reader_zoomed_into(
    desktop_page: object, site_url: str,
) -> None:
    """Keeping the part's width on the page would rescale everything in it, as the packing reshapes it."""
    page = _open_site(desktop_page, site_url, "dependencies/chapters/algebra.html")
    _shut_contents(page)
    map_host = page.locator(".bp-whole-map")
    cards = page.locator('.bp-whole-map .pm-result[data-result^="algebra/"] > rect:first-child')
    playwright.expect(cards).to_have_count(2)
    map_host.get_by_role("button", name="Zoom in").click()
    _paint_frame(page)
    before = _boxes_of(cards)
    assert [side for box in before.values() for side in box[2:]] == pytest.approx([400, 128, 400, 128], abs=1)
    _widen_the_map(page)
    # Let go, the cards keep their size, and the one nearest the stage's middle keeps its height on the page. The repack
    # sets the two side by side, and kept where it was, that card would leave the other cut by the stage's left edge
    # with the right of the stage empty: it moves right only as far as it takes to show both whole, outlines too.
    after, middle = _boxes_of(cards), _nearest(before, page)
    stage = map_host.locator(".pm-stage > svg").bounding_box()
    assert stage is not None
    assert [side for box in after.values() for side in box[2:]] == pytest.approx([400, 128, 400, 128], abs=1)
    assert after[middle][1] == pytest.approx(before[middle][1], abs=1), (middle, before, after)
    assert min(box[0] for box in after.values()) == pytest.approx(stage["x"] + 8, abs=1), (after, stage)
    assert _inside(page, '.bp-whole-map .pm-result[data-result^="algebra/"] > rect:first-child',
                   ".bp-whole-map .pm-stage > svg")


@pytest.mark.parametrize(
    ("chapters_site_url", "wider", "fits"),
    [((2, 2, 2), True, True), ((3,) * 20, False, False), ((12, 12), False, True), ((2, 2, 2), False, True)],
    indirect=["chapters_site_url"],
    ids=["three-chapters-widened", "twenty-chapters-narrowed", "two-chapters-narrowed", "three-chapters-narrowed"],
)
def test_a_drag_that_turns_a_nudged_whole_project_keeps_the_scale_it_was_fitted_at(
    desktop_page: object, chapters_site_url: str, wider: bool, fits: bool,
) -> None:
    """A nudge makes the view the reader's, so the turn puts the card nearest the stage's middle where it was, then
    settles the project. Kept at its width, that card zoomed three chapters of two results in 1.75 times, as the
    landscape packing drew it smaller, and the project ended cut. The whole project's scale is the stage's own, as the
    layout packs it for the stage: at a scale fitted to its new box, twenty chapters narrowed to a portrait stage
    shrank to about half its width. A drag that narrows the stage keeps its left edge, so it moves the stage's middle
    into a chapter: judged as the drag ended, the view was in that chapter, at its scale, which zoomed two chapters of
    twelve in 1.67 times, and three of two out to 0.64 of the whole project's width."""
    page = desktop_page
    if wider:
        page.set_viewport_size({"width": 1280, "height": 700})
    _open_site(page, chapters_site_url, _STATEMENT_PAGE)
    map_host = page.locator(".bp-whole-map")
    reading = page.get_by_role("separator", name="Resize the reading pane")
    if not wider:
        _shut_contents(page)
        _widen_the_map(page)
    whole = map_host.get_by_role("button", name="Whole project")
    whole.click()
    page.wait_for_timeout(800)
    stage = map_host.locator(".pm-stage > svg").bounding_box()
    assert stage is not None
    # A nudge, which pans the project without zooming it.
    page.mouse.move(stage["x"] + stage["width"] / 2, stage["y"] + stage["height"] / 2)
    page.mouse.wheel(0, 20)
    _paint_frame(page)
    if wider:
        _widen_the_map(page)
    else:
        body = page.locator(".bp-dag-body").bounding_box()
        assert body is not None
        _drag(page, reading, body["x"] + 440)
        playwright.expect(map_host).to_have_attribute("data-pm-packed", "portrait")
    # Let go, the project is drawn at the scale Whole project fits it at: as wide as that, and, but for twenty chapters,
    # whole, its cards with it.
    held = _whole_view(page)
    if wider:
        playwright.expect(map_host.locator(".pm-result[data-result] > rect:first-child")).to_have_count(6)
    if fits:
        _assert_inside(held)
        assert _inside(page, ".bp-whole-map .pm-result[data-result] > rect:first-child",
                       ".bp-whole-map .pm-stage > svg")
    whole.click()
    page.wait_for_timeout(800)
    fitted = _whole_view(page)
    assert held["parts"][2] - held["parts"][0] == pytest.approx(fitted["parts"][2] - fitted["parts"][0], abs=1.5), (
        held, fitted)


def test_a_drag_that_turns_the_stage_keeps_a_zoomed_out_whole_project_at_its_scale_and_its_middle_card_in_place(
    desktop_page: object, site_url: str,
) -> None:
    """Fitting the whole project again would undo the reader's zoom, and keeping its old camera would leave the regions
    where the old packing had them."""
    page = desktop_page
    page.set_viewport_size({"width": 1280, "height": 700})
    _open_site(page, site_url, _STATEMENT_PAGE)
    map_host = page.locator(".bp-whole-map")
    whole = map_host.get_by_role("button", name="Whole project")
    whole.click()
    page.wait_for_timeout(800)
    playwright.expect(map_host).to_have_attribute("data-pm-packed", "portrait")
    map_host.get_by_role("button", name="Zoom out").click()
    _paint_frame(page)
    cards = page.locator(".bp-whole-map .pm-result[data-result] > rect:first-child")
    before = _boxes_of(cards)
    _widen_the_map(page)
    # Let go, the card nearest the stage's middle keeps its own middle where it was on the page.
    after, nearest, held = _boxes_of(cards), _nearest(before, page), _whole_view(page)
    middles = [[box[0] + box[2] / 2, box[1] + box[3] / 2] for box in (before[nearest], after[nearest])]
    assert middles[1] == pytest.approx(middles[0], abs=1), nearest
    # And the project is drawn at half its fit, as it was.
    whole.click()
    page.wait_for_timeout(800)
    fitted = _whole_view(page)
    spans = [[view["parts"][2] - view["parts"][0], view["parts"][3] - view["parts"][1]] for view in (held, fitted)]
    assert spans[0] == pytest.approx([span / 2 for span in spans[1]], rel=0.03), (held, fitted)


def test_a_drag_that_turns_a_wide_whole_project_to_portrait_fits_it_again(desktop_page: object, site_url: str) -> None:
    """Kept at the scale the wide stage fitted it at, the whole project would fill less of the stage the drag narrowed."""
    page = desktop_page
    page.set_viewport_size({"width": 1280, "height": 700})
    _open_site(page, site_url, _STATEMENT_PAGE)
    map_host = page.locator(".bp-whole-map")
    _widen_the_map(page)
    whole = map_host.get_by_role("button", name="Whole project")
    whole.click()
    page.wait_for_timeout(800)
    body = page.locator(".bp-dag-body").bounding_box()
    assert body is not None
    _drag(page, page.get_by_role("separator", name="Resize the reading pane"), body["x"] + body["width"] - 760)
    playwright.expect(map_host).to_have_attribute("data-pm-packed", "portrait")
    # Let go, the project is fitted to the narrower stage, as Whole project fits it.
    held = _whole_view(page)
    _assert_inside(held)
    whole.click()
    page.wait_for_timeout(800)
    assert _whole_view(page)["parts"] == pytest.approx(held["parts"], abs=1.5)


def test_a_drag_that_turns_the_stage_keeps_a_crowded_parts_cards_as_large_and_the_middle_one_at_its_height(
    desktop_page: object, marked_math_site_url: str, marked_math_runtime: object,
) -> None:
    """Cards that share their part's box are drawn smaller than its fit, and the repack lays them out anew: a share of the
    part's box would put another card, or a gap, in the middle."""
    from tests.ui.test_integrated_explorer_browser import _routes

    page, site_url = desktop_page, marked_math_site_url
    _routes(page, site_url, marked_math_runtime, graph_client=True)
    page.goto(_site_route(page, site_url, "topology"))
    _ready_site(page)
    _shut_contents(page)
    map_host = page.locator(".bp-whole-map")
    playwright.expect(map_host.locator('.pm-part.pm-focus[data-part="topology"]')).to_have_count(1)
    playwright.expect(map_host).to_have_attribute("data-pm-packed", "portrait")
    cards = map_host.locator('.pm-result[data-result^="topology/"] > rect:first-child')
    # Fitted to the stage, the part's 57 cards share its box, narrower than cards are drawn alone.
    playwright.expect(cards).to_have_count(57)
    assert max(box[2] for box in _boxes_of(cards).values()) < 190
    map_host.get_by_role("button", name="Zoom in").click()
    _paint_frame(page)
    before = _boxes_of(cards)
    _widen_the_map(page)
    # Let go, the card nearest the stage's middle is as large as it was, at its height on the page. Kept where it was,
    # it would leave the stage's left side empty while the part's cards ran off its right edge, so it moves left only as
    # far as it takes to fill the stage from its left edge, 8px in.
    after, middle = _boxes_of(cards), _nearest(before, page)
    stage = map_host.locator(".pm-stage > svg").bounding_box()
    assert stage is not None
    assert after[middle][1:] == pytest.approx(before[middle][1:], abs=1), (middle, before[middle], after[middle])
    assert min(box[0] for box in after.values()) == pytest.approx(stage["x"] + 8, abs=1), (after, stage)
    assert max(box[0] + box[2] for box in after.values()) > stage["x"] + stage["width"], (after, stage)


def _open_on_a_landscape_stage(page: object, site_url: str, runtime: object | None, node: str) -> dict[str, float]:
    """NODE's page with Contents shut, opened again after a narrow reader, so its map opens on a landscape stage. RUNTIME,
    where given, serves the site's MathJax. The body's box."""
    from tests.ui.test_integrated_explorer_browser import _routes

    if runtime is None:
        _offline(page, site_url)
    else:
        _routes(page, site_url, runtime, graph_client=True)
    page.goto(_site_route(page, site_url, node))
    _ready_site(page)
    _shut_contents(page)
    body = page.locator(".bp-dag-body").bounding_box()
    assert body is not None
    _drag(page, page.get_by_role("separator", name="Resize the reading pane"), body["x"] + body["width"] - 300)
    page.reload()
    _ready_site(page)
    playwright.expect(page.locator(".bp-whole-map")).to_have_attribute("data-pm-packed", "landscape")
    return body


def _narrow_a_let_go_statement(
    page: object, site_url: str, runtime: object | None, node: str, width: float, pan: float = 0,
) -> tuple[dict[str, list[float]], dict[str, float]]:
    """The statement NODE opened on a landscape stage and let go of, and the map panned PAN px by the reader, then a
    drag that narrows the stage to WIDTH px, portrait. The cards and box of NODE's chapter on the narrowed stage just
    before the drag ends. RUNTIME, where given, serves the site's MathJax."""
    body = _open_on_a_landscape_stage(page, site_url, runtime, node)
    reading = page.get_by_role("separator", name="Resize the reading pane")
    map_host, canvas = page.locator(".bp-whole-map"), page.locator(".bp-whole-map .pm-stage > svg")
    _map_card(page, node)
    page.wait_for_function("document.querySelector('.bp-dag-integrated')?.getAttribute('aria-busy') !== 'true'")
    canvas.focus()
    page.keyboard.press("Escape")
    playwright.expect(map_host.locator(".pm-result.pm-selected")).to_have_count(0)
    if pan:
        stage = canvas.bounding_box()
        assert stage is not None
        page.mouse.move(stage["x"] + stage["width"] / 2, stage["y"] + stage["height"] / 2)
        page.mouse.wheel(0, pan)
        _paint_frame(page)
    grip = reading.bounding_box()
    assert grip is not None
    y = grip["y"] + grip["height"] / 2
    page.mouse.move(grip["x"] + grip["width"] / 2, y)
    page.mouse.down()
    try:
        page.mouse.move(body["x"] + width, y, steps=8)
        _paint_frame(page)
        chapter = node.split("/")[0]
        before = _boxes_of(map_host.locator(f'.pm-result[data-result^="{chapter}/"] > rect:first-child'))
        part = map_host.locator(f'.pm-part[data-part="{chapter}"] > rect:first-child').bounding_box()
    finally:
        page.mouse.up()
    _paint_frame(page)
    playwright.expect(map_host).to_have_attribute("data-pm-packed", "portrait")
    assert part is not None
    return before, part


def test_a_drag_that_leaves_the_stages_middle_beside_the_part_in_view_keeps_the_statement_let_go_of(
    desktop_page: object, marked_math_site_url: str, marked_math_runtime: object,
) -> None:
    """A drag that narrows the stage can leave its middle beside the part in view, on the whole project. Kept where it
    was then, that part's own middle stayed far off the narrowed stage: no card showed, and the map said the reader was
    between the parts of Topology. The card nearest the stage's middle would be the let-go card's neighbour below. Kept
    where it was, the let-go card stayed cut by the stage's right edge: the settling moved Topology's cards left only
    until they filled the stage from its left edge."""
    page = desktop_page
    # From a statement whose card is in the first of the cards' columns, a drag to 420px leaves the stage's middle left
    # of Topology, and the card's own middle off the stage.
    card = "topology/later-21"
    before, part = _narrow_a_let_go_statement(page, marked_math_site_url, marked_math_runtime, card, 420)
    stage = page.locator(".bp-whole-map .pm-stage > svg").bounding_box()
    assert stage is not None and part["x"] > stage["x"] + stage["width"] / 2, (part, stage)
    assert before[card][0] + before[card][2] / 2 > stage["x"] + stage["width"], (before[card], stage)
    # Let go, the cards keep their size, and the card let go of keeps its height on the page and shows whole: kept where
    # it was, it would be cut by the stage's right edge, so the cards move left only as far as it takes to show it, 8px
    # in. They run off both sides of the stage.
    after = _boxes_of(page.locator('.bp-whole-map .pm-result[data-result^="topology/"] > rect:first-child'))
    sizes = {(round(box[2]), round(box[3])) for box in after.values()}
    assert sizes == {(round(before[card][2]), round(before[card][3]))}, (sizes, before[card])
    assert after[card][1] == pytest.approx(before[card][1], abs=1), (before[card], after[card])
    assert after[card][0] + after[card][2] == pytest.approx(stage["x"] + stage["width"] - 8, abs=1), (
        after[card], stage)
    assert min(box[0] for box in after.values()) < stage["x"], (after, stage)
    assert max(box[0] + box[2] for box in after.values()) > stage["x"] + stage["width"], (after, stage)


def test_a_drag_that_leaves_the_stages_middle_beside_the_part_in_view_settles_that_part_first(
    desktop_page: object, marked_math_site_url: str, marked_math_runtime: object,
) -> None:
    """After a pan, a move of the reader's, no statement is kept as the one let go of, and the card nearest the stage's
    middle is kept, one of Topology's, though the drag leaves the view on the whole project. Settled at the whole
    project alone, where Topology's box runs off both sides of the stage, nothing moved, and the stage's left side
    stayed empty beside Topology's cards."""
    page = desktop_page
    card = "topology/later-0"
    before, part = _narrow_a_let_go_statement(page, marked_math_site_url, marked_math_runtime, card, 420, pan=30)
    map_host = page.locator(".bp-whole-map")
    stage = map_host.locator(".pm-stage > svg").bounding_box()
    assert stage is not None and part["x"] > stage["x"] + stage["width"] / 2, (part, stage)
    # Let go, Topology's cards move left only as far as it takes to fill the stage from its left edge, 8px in, running
    # off its right edge. They are drawn at the whole project's scale, the view's as the drag ends, so smaller than on
    # the statement's page.
    after = _boxes_of(map_host.locator('.pm-result[data-result^="topology/"] > rect:first-child'))
    assert max(box[2] for box in after.values()) < before[card][2], (after, before[card])
    assert min(box[0] for box in after.values()) == pytest.approx(stage["x"] + 8, abs=1), (after, stage)
    assert max(box[0] + box[2] for box in after.values()) > stage["x"] + stage["width"], (after, stage)


def test_a_drag_that_turns_the_stage_settles_the_part_in_view_below_its_pinned_title(
    desktop_page: object, marked_math_site_url: str, marked_math_runtime: object,
) -> None:
    """Settled against the stage's top edge alone, the part's cards would start under its pinned title."""
    page = desktop_page
    before, _ = _narrow_a_let_go_statement(page, marked_math_site_url, marked_math_runtime, "topology/result", 500)
    map_host = page.locator(".bp-whole-map")
    playwright.expect(map_host.locator(".pm-pin")).to_be_visible()
    # Let go, the card let go of keeps its size and, as the narrowing cut it, shows whole, 8px in from the stage's right
    # edge. The cards run off the stage's foot, with room left between the pinned title and the first row, so they move
    # up only as far as it takes to start just below the title.
    after = _boxes_of(map_host.locator('.pm-result[data-result^="topology/"] > rect:first-child'))
    card = "topology/result"
    stage = map_host.locator(".pm-stage > svg").bounding_box()
    assert stage is not None
    assert before[card][0] + before[card][2] > stage["x"] + stage["width"], (before[card], stage)
    assert after[card][0] + after[card][2] == pytest.approx(stage["x"] + stage["width"] - 8, abs=1), (
        after[card], stage)
    assert after[card][2:] == pytest.approx(before[card][2:], abs=1), (before[card], after[card])
    assert min(box[1] for box in after.values()) == pytest.approx(stage["y"] + 44 + 8, abs=1), (after, stage)
    assert max(box[1] + box[3] for box in after.values()) > stage["y"] + stage["height"], (after, stage)


def test_a_drag_that_turns_the_stage_settles_the_part_in_view_below_a_title_that_pins_only_then(
    desktop_page: object, marked_math_site_url: str, marked_math_runtime: object,
) -> None:
    """Base is in Topology's first row, so on its page Topology's title shows above it, unpinned. Judged then, before
    the repack, the title took no room: the cards settled against the stage's top edge, and the title, pinned once they
    had, covered the top of Base and of the cards beside it."""
    page = desktop_page
    card = "topology/base"
    before, part = _narrow_a_let_go_statement(page, marked_math_site_url, marked_math_runtime, card, 500)
    map_host = page.locator(".bp-whole-map")
    stage = map_host.locator(".pm-stage > svg").bounding_box()
    assert stage is not None and part["y"] > stage["y"], (part, stage)
    playwright.expect(map_host.locator(".pm-pin")).to_be_visible()
    # Let go, the cards start just below the title, Base among them, as large as it was and whole.
    after = _boxes_of(map_host.locator('.pm-result[data-result^="topology/"] > rect:first-child'))
    assert after[card][2:] == pytest.approx(before[card][2:], abs=1), (before[card], after[card])
    assert after[card][1] == pytest.approx(stage["y"] + 44 + 8, abs=1), (after[card], stage)
    assert min(box[1] for box in after.values()) == pytest.approx(stage["y"] + 44 + 8, abs=1), (after, stage)
    assert stage["x"] <= after[card][0] and after[card][0] + after[card][2] <= stage["x"] + stage["width"], (
        after[card], stage)


@pytest.mark.parametrize("chapters_site_url", [(24, 2)], indirect=True)
def test_a_drag_that_narrows_the_stage_keeps_the_first_statement_let_go_of_below_the_title_it_pins(
    desktop_page: object, chapters_site_url: str,
) -> None:
    """A chapter of 24 results beside one of 2, its first result let go of on a landscape stage, then a drag to 440px,
    which leaves the stage's middle beside Algebra. No title is pinned until the view is placed, and then Algebra's
    pins over its first row. Judged before the repack, the title took no room, and the first row, Base among it, ended
    under the title."""
    page = desktop_page
    card = "algebra/base"
    before, part = _narrow_a_let_go_statement(page, chapters_site_url, None, card, 440)
    map_host = page.locator(".bp-whole-map")
    stage = map_host.locator(".pm-stage > svg").bounding_box()
    assert stage is not None and part["x"] > stage["x"] + stage["width"] / 2 and part["y"] > stage["y"], (part, stage)
    playwright.expect(map_host.locator(".pm-pin")).to_be_visible()
    # Let go, Algebra's cards start just below the title, Base among them, as large as it was and whole.
    after = _boxes_of(map_host.locator('.pm-result[data-result^="algebra/"] > rect:first-child'))
    assert after[card][2:] == pytest.approx(before[card][2:], abs=1), (before[card], after[card])
    assert after[card][1] == pytest.approx(stage["y"] + 44 + 8, abs=1), (after[card], stage)
    assert min(box[1] for box in after.values()) == pytest.approx(stage["y"] + 44 + 8, abs=1), (after, stage)
    assert stage["x"] <= after[card][0] and after[card][0] + after[card][2] <= stage["x"] + stage["width"], (
        after[card], stage)


@pytest.mark.parametrize("chapters_site_url", [(24, 2)], indirect=True)
def test_a_drag_that_narrows_the_stage_moves_a_first_row_under_the_title_a_let_go_statement_pins_below_it(
    desktop_page: object, chapters_site_url: str,
) -> None:
    """Step 3 of a chapter of 24 results let go of on a landscape stage 700px tall, then a drag to 440px. Placed again
    below the title that pins, Algebra's cards started under it and ran off the stage's foot, so the settling moved
    nothing, and Base and Result stayed under the title."""
    page = desktop_page
    page.set_viewport_size({"width": 1280, "height": 700})
    card = "algebra/step-3"
    before, _ = _narrow_a_let_go_statement(page, chapters_site_url, None, card, 440)
    map_host = page.locator(".bp-whole-map")
    stage = map_host.locator(".pm-stage > svg").bounding_box()
    assert stage is not None
    playwright.expect(map_host.locator(".pm-pin")).to_be_visible()
    # Let go, Algebra's cards start just below the title, step 3 among them, as large as it was and whole.
    after = _boxes_of(map_host.locator('.pm-result[data-result^="algebra/"] > rect:first-child'))
    assert after[card][2:] == pytest.approx(before[card][2:], abs=1), (before[card], after[card])
    assert min(box[1] for box in after.values()) == pytest.approx(stage["y"] + 44 + 8, abs=1), (after, stage)
    assert max(box[1] + box[3] for box in after.values()) > stage["y"] + stage["height"], (after, stage)
    assert stage["y"] <= after[card][1] and after[card][1] + after[card][3] <= stage["y"] + stage["height"], (
        after[card], stage)


@pytest.mark.parametrize("chapters_site_url", [(2, 57)], indirect=True)
def test_a_drag_that_narrows_the_stage_moves_a_zoomed_parts_first_row_below_the_title_it_pins(
    desktop_page: object, chapters_site_url: str,
) -> None:
    """The whole project of a chapter of 2 results and one of 57, zoomed in and moved down a little, then narrowed: no
    statement is let go of, and Topology's title pins once the view is placed. Its cards started under the title and
    ran off the stage's foot, so the settling moved nothing, and the first row stayed under the title."""
    page = desktop_page
    _open_site(page, chapters_site_url, _STATEMENT_PAGE)
    _shut_contents(page)
    _widen_the_map(page)
    map_host = page.locator(".bp-whole-map")
    map_host.get_by_role("button", name="Whole project").click()
    page.wait_for_timeout(800)
    map_host.get_by_role("button", name="Zoom in").click()
    stage = map_host.locator(".pm-stage > svg").bounding_box()
    assert stage is not None
    page.mouse.move(stage["x"] + stage["width"] / 2, stage["y"] + stage["height"] / 2)
    page.mouse.wheel(0, -100)
    _paint_frame(page)
    body = page.locator(".bp-dag-body").bounding_box()
    assert body is not None
    _drag(page, page.get_by_role("separator", name="Resize the reading pane"), body["x"] + 600)
    playwright.expect(map_host).to_have_attribute("data-pm-packed", "portrait")
    # Let go, Topology's title is pinned, and its cards start just below it and run off the stage's foot.
    playwright.expect(map_host.locator(".pm-pin")).to_be_visible()
    after = _boxes_of(map_host.locator('.pm-result[data-result^="topology/"] > rect:first-child'))
    stage = map_host.locator(".pm-stage > svg").bounding_box()
    assert stage is not None
    assert min(box[1] for box in after.values()) == pytest.approx(stage["y"] + 44 + 8, abs=1), (after, stage)
    assert max(box[1] + box[3] for box in after.values()) > stage["y"] + stage["height"], (after, stage)


def test_a_drag_that_narrows_the_stage_shows_a_statement_let_go_of_under_the_title_below_it(
    desktop_page: object, marked_math_site_url: str, marked_math_runtime: object,
) -> None:
    """Topology's page zoomed in and moved down, so Result sits under the pinned title with Base's row above the
    stage, and the settling moves nothing. Let go of, then narrowed, Result moved only as far as the stage's top edge,
    and stayed under the title."""
    page, card = desktop_page, "topology/result"
    body = _open_on_a_landscape_stage(page, marked_math_site_url, marked_math_runtime, "topology")
    map_host, canvas = page.locator(".bp-whole-map"), page.locator(".bp-whole-map .pm-stage > svg")
    playwright.expect(map_host.locator('.pm-part.pm-focus[data-part="topology"]')).to_have_count(1)
    map_host.get_by_role("button", name="Zoom in").click()
    stage = canvas.bounding_box()
    assert stage is not None
    page.mouse.move(stage["x"] + stage["width"] / 2, stage["y"] + stage["height"] / 2)
    page.mouse.wheel(0, -20)
    _paint_frame(page)
    rect = map_host.locator(f'.pm-result[data-result="{card}"] > rect:first-child')
    before = rect.bounding_box()
    assert before is not None
    playwright.expect(map_host.locator(".pm-pin")).to_be_visible()
    assert before["y"] < stage["y"] + 44, (before, stage)
    map_host.locator(f'.pm-result[data-result="{card}"]').click()
    playwright.expect(map_host.locator(f'.pm-result.pm-selected[data-result="{card}"]')).to_have_count(1)
    page.wait_for_function("document.querySelector('.bp-dag-integrated')?.getAttribute('aria-busy') !== 'true'")
    canvas.focus()
    page.keyboard.press("Escape")
    playwright.expect(map_host.locator(".pm-result.pm-selected")).to_have_count(0)
    _drag(page, page.get_by_role("separator", name="Resize the reading pane"), body["x"] + 440)
    playwright.expect(map_host).to_have_attribute("data-pm-packed", "portrait")
    # Let go, Result shows just below the title.
    after, stage = rect.bounding_box(), canvas.bounding_box()
    assert after is not None and stage is not None
    assert after["y"] == pytest.approx(stage["y"] + 44 + 8, abs=1.5), (after, stage)


@pytest.mark.parametrize("move", ["none", "pan", "read"])
def test_a_turn_after_the_reader_lets_go_of_a_statement_keeps_its_card_until_the_view_moves(
    desktop_page: object, marked_math_site_url: str, marked_math_runtime: object, move: str,
) -> None:
    """The map puts a statement's card above the stage's middle, so once the reader lets go of it, the card nearest the
    middle is a neighbour below. Kept instead, that neighbour left the let-go card off the stage in the 57-card
    Topology."""
    from tests.ui.test_integrated_explorer_browser import _routes

    page, site_url, card = desktop_page, marked_math_site_url, "topology/later-21"
    _routes(page, site_url, marked_math_runtime, graph_client=True)
    page.goto(_site_route(page, site_url, "topology"))
    _ready_site(page)
    _shut_contents(page)
    map_host = page.locator(".bp-whole-map")
    playwright.expect(map_host.locator('.pm-part.pm-focus[data-part="topology"]')).to_have_count(1)
    # From the part's page to one of its statements, then Escape on the map.
    reading = page.locator(f'.bp-reading-body .bp-thmwrapper[data-autoform-node-id="{card}"]')
    reading.get_by_role("link", name=re.compile(r"^Link to ")).click()
    page.wait_for_url(_site_route(page, site_url, card))
    _map_card(page, card)
    map_host.locator(".pm-stage > svg").focus()
    page.keyboard.press("Escape")
    playwright.expect(map_host.locator(".pm-result.pm-selected")).to_have_count(0)
    cards, read = map_host.locator('.pm-result[data-result^="topology/"] > rect:first-child'), "topology/later-10"
    if move == "pan":
        # A move of the reader's makes the view theirs.
        stage = map_host.locator(".pm-stage > svg").bounding_box()
        assert stage is not None
        page.mouse.move(stage["x"] + stage["width"] / 2, stage["y"] + stage["height"] / 2)
        page.mouse.wheel(0, 30)
    if move == "read":
        # Read back up the chapter to a statement the stage cuts off, the map flies to it.
        page.locator(".bp-reading-body").evaluate("""(body, id) => {
            const card = body.querySelector(`.bp-thmwrapper[data-autoform-node-id="${id}"]`);
            body.scrollTop += card.getBoundingClientRect().top - body.getBoundingClientRect().top;
        }""", read)
        page.wait_for_function("""id => {
            const card = document.querySelector(`.bp-whole-map .pm-result[data-result="${id}"] > rect`);
            const stage = document.querySelector('.bp-whole-map .pm-stage > svg').getBoundingClientRect();
            const box = card && card.getBoundingClientRect();
            return Boolean(box) && Math.abs(box.left + box.width / 2 - stage.left - stage.width / 2) < 1 &&
              Math.abs(box.top + box.height / 2 - stage.top - stage.height / 2) < 1;
        }""", arg=read)
    _paint_frame(page)
    before = _boxes_of(cards)
    _widen_the_map(page)
    after, stage = _boxes_of(cards), map_host.locator(".pm-stage > svg").bounding_box()
    assert stage is not None
    shown = card in after and stage["x"] < after[card][0] + after[card][2] / 2 < stage["x"] + stage["width"] and (
        stage["y"] < after[card][1] + after[card][3] / 2 < stage["y"] + stage["height"])
    if move == "read":
        # The card the map flew to keeps its size and its place across. The repack lays Topology's first row out under
        # the title that pins, so the cards move down only as far as it takes to show that row below it.
        assert [after[read][0], *after[read][2:]] == pytest.approx([before[read][0], *before[read][2:]], abs=1), (
            before[read], after.get(read))
        assert min(box[1] for box in after.values()) == pytest.approx(stage["y"] + 44 + 8, abs=1), (after, stage)
    if move != "none":
        # After the move, the turn keeps the card nearest the stage's middle instead, which leaves the let-go card off
        # the stage.
        assert not shown, after.get(card)
        return
    # Let go, the card is as large as it was and shows whole. The cards move only as far as it takes to leave no side
    # of the stage empty: they reach its left edge and its foot, 8px in.
    assert shown, after.get(card)
    assert after[card][2:] == pytest.approx(before[card][2:], abs=1), (before[card], after[card])
    assert stage["x"] <= after[card][0] and after[card][0] + after[card][2] <= stage["x"] + stage["width"], after[card]
    assert stage["y"] <= after[card][1] and after[card][1] + after[card][3] <= stage["y"] + stage["height"], after[card]
    assert min(box[0] for box in after.values()) == pytest.approx(stage["x"] + 8, abs=1), (after, stage)
    assert max(box[1] + box[3] for box in after.values()) == pytest.approx(stage["y"] + stage["height"] - 8, abs=1), (
        after, stage)


def test_a_turn_keeps_a_statement_let_go_of_beside_sections_as_large(desktop_page: object, sectioned_site_url: str) -> None:
    """A part's own results beside its sections are drawn at a scale that follows how crowded they sit in their box,
    which the repack changes. Kept at the part's scale, a statement let go of there changed size as the stage turned."""
    page, node = _open_site(desktop_page, sectioned_site_url, "dependencies/chapters/algebra.html"), "algebra/own-2"
    _shut_contents(page)
    page.goto(_site_route(page, sectioned_site_url, node))
    _ready_site(page)
    map_host = page.locator(".bp-whole-map")
    playwright.expect(map_host).to_have_attribute("data-pm-packed", "portrait")
    _map_card(page, node)
    map_host.locator(".pm-stage > svg").focus()
    page.keyboard.press("Escape")
    playwright.expect(map_host.locator(".pm-result.pm-selected")).to_have_count(0)
    card = map_host.locator(f'.pm-result[data-result="{node}"] > rect:first-child')
    before = card.bounding_box()
    # Close enough that it carries its title.
    assert before is not None and before["width"] >= 120, before
    _widen_the_map(page)
    # Let go, it keeps its size, with its middle on the stage.
    after, stage = card.bounding_box(), map_host.locator(".pm-stage > svg").bounding_box()
    assert after is not None and stage is not None
    assert [after["width"], after["height"]] == pytest.approx([before["width"], before["height"]], abs=1), (before, after)
    assert stage["x"] < after["x"] + after["width"] / 2 < stage["x"] + stage["width"], (after, stage)
    assert stage["y"] < after["y"] + after["height"] / 2 < stage["y"] + stage["height"], (after, stage)


@pytest.mark.parametrize("selected", [False, True], ids=["picked", "picked-after-a-statement"])
def test_a_drag_that_turns_the_stage_looks_inside_a_picked_part_too_large_to_hold(
    desktop_page: object, marked_math_site_url: str, marked_math_runtime: object, selected: bool,
) -> None:
    """A picked part too large to show whole at its scale gives way to the centre rule. Looked for from the part the
    view is in, the card kept was Topology's, and the picked Algebra's cards ended above the stage, smaller. A pick
    lets go of a selected statement too, which is not kept in its place."""
    from tests.ui.test_integrated_explorer_browser import _routes

    page, site_url = desktop_page, marked_math_site_url
    _routes(page, site_url, marked_math_runtime, graph_client=True)
    _without_relations(page)
    page.goto(_site_route(page, site_url, "topology"))
    _ready_site(page)
    _shut_contents(page)
    body = page.locator(".bp-dag-body").bounding_box()
    assert body is not None
    reading = page.get_by_role("separator", name="Resize the reading pane")
    _drag(page, reading, body["x"] + body["width"] - 300)
    map_host = page.locator(".bp-whole-map")
    map_host.get_by_role("button", name="Whole project").click()
    page.wait_for_timeout(800)
    if selected:
        # A statement of Topology's picked on the map, which leaves the view where it is.
        map_host.locator('.pm-result[data-result="topology/later-21"]').click()
        page.wait_for_url(_site_route(page, site_url, "topology/later-21"))
        playwright.expect(map_host.locator('.pm-result.pm-selected[data-result="topology/later-21"]')).to_have_count(1)
    rect = map_host.locator('.pm-part[data-part="algebra"] > rect:first-child')
    box = rect.bounding_box()
    assert box is not None
    page.mouse.click(box["x"] + 12, box["y"] + 8)
    playwright.expect(map_host.locator('.pm-part.pm-picked[data-part="algebra"]')).to_have_count(1)
    playwright.expect(map_host.locator(".pm-result.pm-selected")).to_have_count(0)
    cards = map_host.locator('.pm-result[data-result^="algebra/"] > rect:first-child')
    _paint_frame(page)
    before = _boxes_of(cards)
    _drag(page, reading, body["x"] + 440)
    playwright.expect(map_host).to_have_attribute("data-pm-packed", "portrait")
    after, nearest = _boxes_of(cards), _nearest(before, page)
    stage, part = map_host.locator(".pm-stage > svg").bounding_box(), rect.bounding_box()
    assert stage is not None and part is not None and set(after) == set(before), (before, after)
    # At its scale the part is wider than the stage the drag left, so it gave way.
    assert part["width"] > stage["width"], (part, stage)
    # Let go, its cards keep their size and show whole, the one nearest the stage's middle at its height on the page,
    # moved only as far as that takes.
    assert [size for name in sorted(after) for size in after[name][2:]] == pytest.approx(
        [size for name in sorted(after) for size in before[name][2:]], abs=1), (before, after)
    assert _inside(page, '.bp-whole-map .pm-result[data-result^="algebra/"] > rect:first-child',
                   ".bp-whole-map .pm-stage > svg")
    assert after[nearest][1] == pytest.approx(before[nearest][1], abs=1), (nearest, before[nearest], after[nearest])
    assert max(box[0] + box[2] for box in after.values()) == pytest.approx(stage["x"] + stage["width"] - 8, abs=1), (
        after, stage)


def test_a_drag_that_turns_a_parts_page_the_reader_nudged_keeps_it_at_its_pages_scale(
    desktop_page: object, sectioned_site_url: str,
) -> None:
    """The view keeps the scale of the part it is in as the drag ends, here the whole project, as Algebra fills less
    than 45% of the widened stage; not that of the section holding the card nearest its middle, whose scale follows a
    shape the repack changes. Kept at that section's scale, Algebra's other cards shrank by two fifths, and two of its
    sections closed."""
    page = _open_site(desktop_page, sectioned_site_url, "dependencies/chapters/algebra.html")
    _shut_contents(page)
    map_host = page.locator(".bp-whole-map")
    playwright.expect(map_host.locator('.pm-part.pm-focus[data-part="algebra"]')).to_have_count(1)
    # A nudge, a move of the reader's, so the turn does not fit the page again.
    stage = map_host.locator(".pm-stage > svg").bounding_box()
    assert stage is not None
    page.mouse.move(stage["x"] + stage["width"] / 2, stage["y"] + stage["height"] / 2)
    page.mouse.wheel(0, 40)
    _paint_frame(page)
    cards = map_host.locator('.pm-result[data-result^="algebra/"] > rect:first-child')
    _widen_the_map(page)
    # Let go, Algebra is drawn at about the scale its page has at this width: every section open, as there, and its
    # cards within a tenth of their width there.
    held = {name: box[2] for name, box in _boxes_of(cards).items()}
    playwright.expect(map_host.locator('.pm-part.pm-tile[data-part^="algebra/s"]')).to_have_count(0)
    page.reload()
    _ready_site(page)
    playwright.expect(map_host.locator('.pm-part.pm-open[data-part^="algebra/s"]')).to_have_count(4)
    _paint_frame(page)
    fresh = {name: box[2] for name, box in _boxes_of(cards).items()}
    shared = sorted(set(held) & set(fresh))
    assert len(shared) >= 8, (held, fresh)
    assert [held[name] for name in shared] == pytest.approx([fresh[name] for name in shared], rel=0.1), (held, fresh)


def test_a_drag_that_turns_the_stage_holds_a_crowded_picked_part_with_its_cards_as_large(
    desktop_page: object, marked_math_site_url: str, marked_math_runtime: object,
) -> None:
    """A picked part is held at the scale its cards are drawn at. At its box's fit instead, the picked Topology, whose 57
    cards share its box, was too large to hold when the stage turned, and moved."""
    from tests.ui.test_integrated_explorer_browser import _routes

    page, site_url = desktop_page, marked_math_site_url
    _routes(page, site_url, marked_math_runtime, graph_client=True)
    page.goto(_site_route(page, site_url, "topology"))
    _ready_site(page)
    _shut_contents(page)
    body = page.locator(".bp-dag-body").bounding_box()
    assert body is not None
    _drag(page, page.get_by_role("separator", name="Resize the reading pane"), body["x"] + 440)
    map_host = page.locator(".bp-whole-map")
    map_host.get_by_role("button", name="Whole project").click()
    page.wait_for_timeout(800)
    rect = map_host.locator('.pm-part[data-part="topology"] > rect:first-child')
    box = rect.bounding_box()
    assert box is not None
    page.mouse.click(box["x"] + 12, box["y"] + 8)
    playwright.expect(map_host.locator('.pm-part.pm-picked[data-part="topology"]')).to_have_count(1)
    cards = map_host.locator('.pm-result[data-result^="topology/"] > rect:first-child')
    _paint_frame(page)
    before, corner = _boxes_of(cards), rect.bounding_box()
    _widen_the_map(page)
    # Let go, it shows whole where it was, its cards as large as they were.
    after, now = _boxes_of(cards), rect.bounding_box()
    assert corner is not None and now is not None and set(after) == set(before), (before, after)
    assert [now["x"], now["y"]] == pytest.approx([corner["x"], corner["y"]], abs=1.5), (corner, now)
    assert [size for name in sorted(after) for size in after[name][2:]] == pytest.approx(
        [size for name in sorted(after) for size in before[name][2:]], abs=1), (before, after)
    assert _inside(page, '.bp-whole-map .pm-part[data-part="topology"] > rect:first-child', ".bp-whole-map .pm-stage > svg")


def test_a_drag_that_turns_a_parts_page_holds_a_section_picked_on_it(desktop_page: object, sectioned_site_url: str) -> None:
    """One click on a section of a part's page picks it and leaves the page framed. Fitted again as the page, the turn
    would not hold the section the reader picked."""
    page = _open_site(desktop_page, sectioned_site_url, "dependencies/chapters/algebra.html")
    _shut_contents(page)
    body = page.locator(".bp-dag-body").bounding_box()
    assert body is not None
    # Opened again after a narrow reader, so the page's map opens on a landscape stage.
    reading = page.get_by_role("separator", name="Resize the reading pane")
    _drag(page, reading, body["x"] + body["width"] - 300)
    page.reload()
    _ready_site(page)
    map_host = page.locator(".bp-whole-map")
    playwright.expect(map_host).to_have_attribute("data-pm-packed", "landscape")
    playwright.expect(map_host.locator('.pm-part.pm-focus[data-part="algebra"]')).to_have_count(1)
    rect = map_host.locator('.pm-part[data-part="algebra/s2"] > rect:first-child')
    box = rect.bounding_box()
    assert box is not None
    page.mouse.click(box["x"] + 12, box["y"] + 8)
    playwright.expect(map_host.locator('.pm-part.pm-picked[data-part="algebra/s2"]')).to_have_count(1)
    cards = map_host.locator('.pm-result[data-result^="algebra/s2/"] > rect:first-child')
    _paint_frame(page)
    before = _boxes_of(cards)
    _drag(page, reading, body["x"] + 600)
    playwright.expect(map_host).to_have_attribute("data-pm-packed", "portrait")
    # Let go, the section shows whole, its cards as large as they were.
    after = _boxes_of(cards)
    assert set(after) == set(before), (before, after)
    assert [size for name in sorted(after) for size in after[name][2:]] == pytest.approx(
        [size for name in sorted(after) for size in before[name][2:]], abs=1), (before, after)
    assert _inside(page, '.bp-whole-map .pm-part[data-part="algebra/s2"] > rect:first-child', ".bp-whole-map .pm-stage > svg")


def test_a_drag_that_turns_a_parts_page_holds_a_statement_selected_on_it(desktop_page: object, site_url: str) -> None:
    """A click on a card of a part's page selects its statement and leaves the view, and the page's framing, as they
    were. Fitted again as the page, the turn would move the card the reader chose."""
    _without_relations(desktop_page)
    page = _open_site(desktop_page, site_url, "dependencies/chapters/algebra.html")
    _shut_contents(page)
    map_host = page.locator(".bp-whole-map")
    playwright.expect(map_host.locator('.pm-part.pm-focus[data-part="algebra"]')).to_have_count(1)
    map_host.locator('.pm-result[data-result="algebra/result"]').click()
    page.wait_for_url(_site_route(page, site_url, "algebra/result"))
    card = map_host.locator('.pm-result.pm-selected[data-result="algebra/result"] > rect:first-child')
    playwright.expect(card).to_have_count(1)
    _paint_frame(page)
    before = card.bounding_box()
    assert before is not None
    _widen_the_map(page)
    # Let go, it keeps its place and its size.
    after = card.bounding_box()
    assert after is not None
    assert [after["x"], after["y"], after["width"]] == pytest.approx(
        [before["x"], before["y"], before["width"]], abs=1), (before, after)


def test_a_drag_that_narrows_the_stage_below_the_selected_cards_width_shows_it_from_its_left_edge(
    desktop_page: object, site_url: str,
) -> None:
    """A card wider than the stage cannot show whole: it keeps its scale and shows from its left edge, 8px in. Given
    way to the centre rule instead, as a part too large to hold does, it ended 237px lower, its left side cut off."""
    page = desktop_page
    _landscape_statement_page(page, site_url)
    map_host = page.locator(".bp-whole-map")
    map_host.get_by_role("button", name="Zoom in").click()
    _paint_frame(page)
    card = map_host.locator('.pm-result.pm-selected[data-result="algebra/result"] > rect:first-child')
    before = card.bounding_box()
    body = page.locator(".bp-dag-body").bounding_box()
    assert before is not None and body is not None
    _drag(page, page.get_by_role("separator", name="Resize the reading pane"), body["x"] + 440)
    playwright.expect(map_host).to_have_attribute("data-pm-packed", "portrait")
    after, stage = card.bounding_box(), map_host.locator(".pm-stage > svg").bounding_box()
    assert after is not None and stage is not None and after["width"] > stage["width"], (after, stage)
    # Let go, it is as wide as it was, at its height on the page, its left edge 8px in, less its outline's 1.25px.
    assert after["width"] == pytest.approx(before["width"], abs=1), (before, after)
    assert after["y"] == pytest.approx(before["y"], abs=1), (before, after)
    assert after["x"] == pytest.approx(stage["x"] + 8 - 1.25, abs=1), (after, stage)


def test_a_drag_that_turns_the_stage_holds_no_selected_card_the_map_does_not_draw(
    desktop_page: object, sectioned_site_url: str,
) -> None:
    """Zoomed out until its section closes, a selected card is not drawn. Held all the same, it set the view's scale
    and place, which left Algebra cut by the stage's left edge."""
    page = _open_site(desktop_page, sectioned_site_url, "dependencies/chapters/algebra.html")
    _shut_contents(page)
    body = page.locator(".bp-dag-body").bounding_box()
    assert body is not None
    _drag(page, page.get_by_role("separator", name="Resize the reading pane"), body["x"] + 440)
    page.goto(_site_route(page, sectioned_site_url, "algebra/s1/step-3"))
    _ready_site(page)
    _map_card(page, "algebra/s1/step-3")
    map_host = page.locator(".bp-whole-map")
    for _ in range(3):
        map_host.get_by_role("button", name="Zoom out").click()
    _paint_frame(page)
    playwright.expect(map_host.locator('.pm-part.pm-tile[data-part="algebra/s1"]')).to_have_count(1)
    playwright.expect(map_host.locator(".pm-result.pm-selected")).to_have_count(0)
    _widen_the_map(page)
    # Let go, the project shows whole.
    _assert_inside(_whole_view(page))


def test_a_drag_that_turns_the_stage_brings_a_picked_part_back_whole_where_it_was(desktop_page: object, site_url: str) -> None:
    """Keeping the point at the stage's centre would leave a picked part the reader had pushed to the stage's edge cut by it."""
    page = desktop_page
    box = _pick_topology_on_the_whole_project(page, site_url)
    rect = page.locator('.bp-whole-map .pm-part[data-part="topology"] > rect:first-child')
    cards = page.locator('.bp-whole-map .pm-result[data-result^="topology/"] > rect:first-child')
    playwright.expect(cards).to_have_count(2)
    canvas, before = page.locator(".bp-whole-map .pm-stage > svg"), _boxes(cards)
    stage = canvas.bounding_box()
    assert stage is not None
    # Pushed down until its lower third is off the stage, its middle still on it.
    page.mouse.move(stage["x"] + stage["width"] / 2, stage["y"] + stage["height"] / 2)
    page.mouse.wheel(0, box["y"] + box["height"] * 2 / 3 - stage["y"] - stage["height"])
    _paint_frame(page)
    pushed, bottom = rect.bounding_box(), stage["y"] + stage["height"]
    assert pushed is not None and pushed["y"] + pushed["height"] / 2 < bottom - 20 < pushed["y"] + pushed["height"] - 40, (pushed, stage)
    _widen_the_map(page)
    # Let go, it shows whole, its outline too, and its top-left corner is where it was, or as near as showing it whole allows.
    after, stage = rect.bounding_box(), canvas.bounding_box()
    assert after is not None and stage is not None
    right, bottom = stage["x"] + stage["width"], stage["y"] + stage["height"]
    assert stage["x"] <= after["x"] and after["x"] + after["width"] <= right, (after, stage)
    assert stage["y"] <= after["y"] and after["y"] + after["height"] <= bottom, (after, stage)
    # A picked part's 3px outline reaches 1.5px past its box, which keeps 8px clear of the edge it is held against.
    held = [right - 8 + 1.5, bottom - 8 + 1.5]
    ends = [after["x"] + after["width"], after["y"] + after["height"]]
    assert after["x"] == pytest.approx(pushed["x"], abs=1) or ends[0] == pytest.approx(held[0], abs=1.5), (pushed, after, stage)
    assert after["y"] == pytest.approx(pushed["y"], abs=1) or ends[1] == pytest.approx(held[1], abs=1.5), (pushed, after, stage)
    # And as large as it was: its cards keep their size.
    held = _boxes(cards)
    assert held[2::4] + held[3::4] == pytest.approx(before[2::4] + before[3::4], abs=1)


def test_a_drag_that_turns_the_stage_fits_a_parts_page_again_after_a_click_picks_the_part(
    desktop_page: object, site_url: str,
) -> None:
    """One click on a part's background on its page picks the part and leaves the view as it was. Taken for the
    reader's own move, the pick would drop the page's framing, and the turn would hold the part instead of fitting
    it."""
    page = _open_site(desktop_page, site_url, "dependencies/chapters/algebra.html")
    _shut_contents(page)
    map_host = page.locator(".bp-whole-map")
    playwright.expect(map_host.locator('.pm-part.pm-focus[data-part="algebra"]')).to_have_count(1)
    box = map_host.locator('.pm-part[data-part="algebra"] > rect:first-child').bounding_box()
    stage = map_host.locator(".pm-stage > svg").bounding_box()
    assert box is not None and stage is not None
    page.mouse.click(max(box["x"], stage["x"]) + 12, max(box["y"], stage["y"]) + 60)
    playwright.expect(map_host.locator('.pm-part.pm-picked[data-part="algebra"]')).to_have_count(1)
    cards = map_host.locator('.pm-result[data-result^="algebra/"] > rect:first-child')
    _widen_the_map(page)
    held = _boxes(cards)
    # Let go, the page is fitted again: its cards are where the page opened at this width puts them.
    page.reload()
    _ready_site(page)
    playwright.expect(cards).to_have_count(2)
    _paint_frame(page)
    assert _boxes(cards) == pytest.approx(held, abs=1)


def test_a_drag_that_turns_the_stage_keeps_a_picked_part_with_sections_at_its_share_of_the_stage(
    desktop_page: object, sectioned_site_url: str,
) -> None:
    """A part with sections lays its own results' box out beside them, and its own cards' scale follows how crowded they
    are in that box, which the repack changes. Kept at that scale, Topology here shrank to about three quarters of its
    share of the stage."""
    page = desktop_page
    page.set_viewport_size({"width": 1280, "height": 700})
    _open_site(page, sectioned_site_url, "dependencies/chapters/topology.html")
    map_host = page.locator(".bp-whole-map")
    map_host.get_by_role("button", name="Whole project").click()
    page.wait_for_timeout(800)
    rect = map_host.locator('.pm-part[data-part="topology"] > rect:first-child')
    box = rect.bounding_box()
    assert box is not None
    page.mouse.click(box["x"] + 12, box["y"] + 8)
    playwright.expect(map_host.locator('.pm-part.pm-picked[data-part="topology"]')).to_have_count(1)
    canvas = map_host.locator(".pm-stage > svg")
    before, narrow = rect.bounding_box(), canvas.bounding_box()
    _widen_the_map(page)
    # Let go, it keeps the scale its content is laid out at, its fit's: as wide a share of the stage as it was.
    after, wide = rect.bounding_box(), canvas.bounding_box()
    assert before is not None and narrow is not None and after is not None and wide is not None
    assert after["width"] / wide["width"] == pytest.approx(before["width"] / narrow["width"], rel=0.03), (before, after)


def test_a_drag_that_turns_the_stage_keeps_the_scale_of_a_picked_part_the_reader_zoomed_into(
    desktop_page: object, site_url: str,
) -> None:
    """Refitting a picked part among its neighbours, as a pick from a list shows it, would zoom out of a part the reader
    had zoomed into."""
    page = desktop_page
    box = _pick_topology_on_the_whole_project(page, site_url)
    stage = page.locator(".bp-whole-map .pm-stage > svg").bounding_box()
    assert stage is not None
    # Moved to the middle of the stage, then zoomed into until it is larger than the stage.
    middle = (stage["x"] + stage["width"] / 2, stage["y"] + stage["height"] / 2)
    page.mouse.move(*middle)
    page.mouse.wheel(box["x"] + box["width"] / 2 - middle[0], box["y"] + box["height"] / 2 - middle[1])
    for _ in range(2):
        page.locator(".bp-whole-map").get_by_role("button", name="Zoom in").click()
    _paint_frame(page)
    cards = page.locator('.bp-whole-map .pm-result[data-result^="topology/"] > rect:first-child')
    before = _boxes_of(cards)
    assert before
    _widen_the_map(page)
    # Let go, too large to show whole, it gives way to the centre rule: the card nearest the stage's middle stays where it
    # was on the page, as large as it was.
    after, nearest = _boxes_of(cards), _nearest(before, page)
    assert after[nearest] == pytest.approx(before[nearest], abs=1), nearest


def test_a_drag_that_turns_the_stage_keeps_the_scale_of_a_statements_view_after_the_reader_lets_go_of_it(
    desktop_page: object, site_url: str,
) -> None:
    """Refitting the statement's part, as a part's page is fitted, would shrink the view the map came to for a statement
    the reader then let go of."""
    page = _open_site(desktop_page, site_url, "dependencies/chapters/algebra.html")
    _shut_contents(page)
    map_host = page.locator(".bp-whole-map")
    playwright.expect(map_host.locator('.pm-part.pm-focus[data-part="algebra"]')).to_have_count(1)
    # From the part's page to one of its statements: the map flies from the part's view to the statement's card.
    reading = page.locator('.bp-reading-body .bp-thmwrapper[data-autoform-node-id="algebra/result"]')
    reading.get_by_role("link", name=re.compile(r"^Link to ")).click()
    page.wait_for_url(_site_route(page, site_url, "algebra/result"))
    _map_card(page, "algebra/result")
    # Escape on the map lets go of the statement and leaves the view where it is.
    map_host.locator(".pm-stage > svg").focus()
    page.keyboard.press("Escape")
    playwright.expect(map_host.locator(".pm-result.pm-selected")).to_have_count(0)
    card = map_host.locator('.pm-result[data-result="algebra/result"] > rect:first-child')
    before = card.bounding_box()
    # Closer than the part's fit, at which its cards are 200px wide.
    assert before is not None and before["width"] > 210, before
    _widen_the_map(page)
    # Let go, the card let go of keeps its size and its height on the page. The repack sets Base beside it, cut by the
    # stage's left edge were the card kept where it was, so the two move right only as far as it takes to show both.
    after, stage = card.bounding_box(), map_host.locator(".pm-stage > svg").bounding_box()
    cards = _boxes_of(map_host.locator('.pm-result[data-result^="algebra/"] > rect:first-child'))
    assert after is not None and stage is not None and after["width"] == pytest.approx(before["width"], abs=1)
    assert after["y"] == pytest.approx(before["y"], abs=1), (before, after)
    assert min(box[0] for box in cards.values()) == pytest.approx(stage["x"] + 8, abs=1), (cards, stage)
    assert _inside(page, '.bp-whole-map .pm-result[data-result^="algebra/"] > rect:first-child',
                   ".bp-whole-map .pm-stage > svg")


def test_a_drag_that_turns_the_stage_keeps_a_parts_page_the_reader_zoomed_while_a_statement_was_selected(
    desktop_page: object, site_url: str,
) -> None:
    """A zoom while a statement is selected keeps the part the view is in, so had it kept the map's framing too, letting
    go of the statement would have the turn fit the part again."""
    _without_relations(desktop_page)
    page = _open_site(desktop_page, site_url, "dependencies/chapters/algebra.html")
    _shut_contents(page)
    map_host = page.locator(".bp-whole-map")
    playwright.expect(map_host.locator('.pm-part.pm-focus[data-part="algebra"]')).to_have_count(1)
    # A statement picked on the map, which leaves the view where it is; then a zoom, and the statement let go of.
    map_host.locator('.pm-result[data-result="algebra/result"]').click()
    page.wait_for_url(_site_route(page, site_url, "algebra/result"))
    playwright.expect(map_host.locator('.pm-result.pm-selected[data-result="algebra/result"]')).to_have_count(1)
    map_host.get_by_role("button", name="Zoom in").click()
    map_host.locator(".pm-stage > svg").focus()
    page.keyboard.press("Escape")
    playwright.expect(map_host.locator(".pm-result.pm-selected")).to_have_count(0)
    cards = map_host.locator('.pm-result[data-result^="algebra/"] > rect:first-child')
    before = _boxes_of(cards)
    assert [side for box in before.values() for side in box[2:]] == pytest.approx([400, 128, 400, 128], abs=1)
    _widen_the_map(page)
    # Let go, the zoom holds: the cards are as large as they were.
    after = _boxes_of(cards)
    assert [side for box in after.values() for side in box[2:]] == pytest.approx([400, 128, 400, 128], abs=1)


def test_a_flight_under_way_as_a_drag_turns_the_stage_lands_and_nothing_moves_after(desktop_page: object, site_url: str) -> None:
    """A flight left under way would carry on after the repack, toward a place worked out for the old packing."""
    page = desktop_page
    start = _landscape_statement_page(page, site_url)
    map_host = page.locator(".bp-whole-map")
    grip = page.get_by_role("separator", name="Resize the reading pane").bounding_box()
    assert grip is not None
    y = grip["y"] + grip["height"] / 2
    page.mouse.move(grip["x"] + grip["width"] / 2, y)
    page.mouse.down()
    try:
        page.mouse.move(start["x"] + start["width"] * 0.3, y, steps=1)
        _paint_frame(page)
        # The book sends the map to another statement while the drag goes on, and the map flies to its card.
        page.locator(".bp-dag-viewer").evaluate("node => node.setAttribute('data-map-start', 'algebra/base')")
        playwright.expect(map_host.locator('.pm-result.pm-selected[data-result="algebra/base"]')).to_have_count(1)
    finally:
        page.mouse.up()
    _paint_frame(page)
    playwright.expect(map_host).to_have_attribute("data-pm-packed", "portrait")
    # Let go, the card is where the flight was taking it, its middle 0.3 of the way down the stage, where the map puts a
    # statement's card, and nothing moves after.
    card = map_host.locator('.pm-result.pm-selected[data-result="algebra/base"]')
    now, stage = card.bounding_box(), page.locator(".bp-whole-map .pm-stage > svg").bounding_box()
    assert now is not None and stage is not None
    assert now["x"] + now["width"] / 2 == pytest.approx(stage["x"] + stage["width"] / 2, abs=2), (now, stage)
    assert now["y"] + now["height"] / 2 == pytest.approx(stage["y"] + stage["height"] * 0.3, abs=2), (now, stage)
    for _ in range(3):
        page.wait_for_timeout(250)
        _paint_frame(page)
        _still(card, now)


def test_a_drag_that_brings_the_selected_card_into_view_keeps_it_there_when_the_stage_turns(
    desktop_page: object, site_url: str,
) -> None:
    """Held only if in view as the drag began, a card the drag brought into view would move as the world repacked."""
    page = _open_site(desktop_page, site_url, _STATEMENT_PAGE)
    _shut_contents(page)
    map_host = page.locator(".bp-whole-map")
    playwright.expect(map_host).to_have_attribute("data-pm-packed", "portrait")
    card, canvas = _map_card(page, "algebra/result"), page.locator(".bp-whole-map .pm-stage > svg")
    stage, start = canvas.bounding_box(), card.bounding_box()
    assert stage is not None and start is not None
    right = stage["x"] + stage["width"]
    # Moved right until its middle is just past the stage's edge.
    page.mouse.move(stage["x"] + stage["width"] / 2, stage["y"] + stage["height"] / 2)
    page.mouse.wheel(start["x"] + start["width"] / 2 - right - 20, 0)
    _paint_frame(page)
    pushed = card.bounding_box()
    assert pushed is not None and pushed["x"] + pushed["width"] / 2 > right + 10, (pushed, stage)
    grip, body = page.get_by_role("separator", name="Resize the reading pane").bounding_box(), page.locator(".bp-dag-body").bounding_box()
    assert grip is not None and body is not None
    y = grip["y"] + grip["height"] / 2
    page.mouse.move(grip["x"] + grip["width"] / 2, y)
    page.mouse.down()
    try:
        # A drag that widens the stage to landscape brings the card into view where it is on the page.
        page.mouse.move(body["x"] + body["width"] - 300, y, steps=4)
        _paint_frame(page)
        shown, wide = card.bounding_box(), canvas.bounding_box()
        assert shown is not None and wide is not None and shown["x"] + shown["width"] < wide["x"] + wide["width"] - 20, (shown, wide)
    finally:
        page.mouse.up()
    _paint_frame(page)
    playwright.expect(map_host).to_have_attribute("data-pm-packed", "landscape")
    # Let go, it stays where it came into view, as wide as it was.
    for _ in range(3):
        _still(card, shown)
        assert card.bounding_box()["width"] == pytest.approx(shown["width"], abs=1)
        page.wait_for_timeout(250)
        _paint_frame(page)


@pytest.mark.parametrize("let_go", [False, True], ids=["selected", "let-go"])
def test_a_drag_that_turns_the_stage_leaves_a_card_moved_mostly_off_it_where_the_centre_rule_puts_it(
    desktop_page: object, site_url: str, let_go: bool,
) -> None:
    """Held whatever the view, or because its corner showed, a card the reader had moved mostly past the stage's edge
    would be brought back against that edge at its height when the stage turned, not placed by the centre rule. Kept
    instead as the statement let go of after the move, it set where the project landed: 2px below the stage's top edge,
    not 8px."""
    page = desktop_page
    start = _landscape_statement_page(page, site_url)
    map_host = page.locator(".bp-whole-map")
    stage = map_host.locator(".pm-stage > svg").bounding_box()
    assert stage is not None
    right = stage["x"] + stage["width"]
    # Moved right until its middle is just past the stage's edge, its left part still on the stage.
    page.mouse.move(stage["x"] + stage["width"] / 2, stage["y"] + stage["height"] / 2)
    page.mouse.wheel(start["x"] + start["width"] / 2 - right - 20, 0)
    _paint_frame(page)
    card = map_host.locator('.pm-result[data-result="algebra/result"]')
    pushed = card.bounding_box()
    assert pushed is not None and pushed["x"] < right - 20 and pushed["x"] + pushed["width"] / 2 > right + 10, (pushed, stage)
    if let_go:
        # Escape on the map lets go of the statement there.
        map_host.locator(".pm-stage > svg").focus()
        page.keyboard.press("Escape")
        playwright.expect(map_host.locator(".pm-result.pm-selected")).to_have_count(0)
    body = page.locator(".bp-dag-body").bounding_box()
    assert body is not None
    _drag(page, page.get_by_role("separator", name="Resize the reading pane"), body["x"] + 500)
    playwright.expect(map_host).to_have_attribute("data-pm-packed", "portrait")
    # Let go, it is not held: a held card would show whole against the stage's right edge, at its height on the page.
    # The centre rule keeps the other card, the one nearer the stage's middle, and shows the two whole.
    now = card.bounding_box()
    narrow = page.locator(".bp-whole-map .pm-stage > svg").bounding_box()
    assert now is not None and narrow is not None
    held = [narrow["x"] + narrow["width"] - 8 - pushed["width"], pushed["y"]]
    assert abs(now["x"] - held[0]) > 20 or abs(now["y"] - held[1]) > 20, (now, held)
    assert _inside(page, '.bp-whole-map .pm-result[data-result^="algebra/"] > rect:first-child',
                   ".bp-whole-map .pm-stage > svg")
    # The stage's middle is on the whole project, beside Algebra, and the project's regions run off the stage's right
    # edge and foot, so the project fills the stage from its top-left corner, 8px in.
    region = page.locator('.bp-whole-map .pm-part[data-part="algebra"] > rect:first-child').bounding_box()
    assert region is not None
    assert [region["x"], region["y"]] == pytest.approx([narrow["x"] + 8, narrow["y"] + 8], abs=1.5), (region, narrow)


def test_a_window_resize_that_turns_the_stage_still_goes_to_the_pages_place(desktop_page: object, site_url: str) -> None:
    """Repacked in place, a turn made by resizing the window, not by dragging a pane, would leave the map where the reader
    had moved it rather than at the page's place."""
    page = _open_site(desktop_page, site_url, _STATEMENT_PAGE)
    map_host = page.locator(".bp-whole-map")
    playwright.expect(map_host).to_have_attribute("data-pm-packed", "portrait")
    card, canvas = _map_card(page, "algebra/result"), page.locator(".bp-whole-map .pm-stage > svg")
    stage = canvas.bounding_box()
    assert stage is not None
    # Moved away from the statement's card.
    page.mouse.move(stage["x"] + stage["width"] / 2, stage["y"] + stage["height"] / 2)
    page.mouse.wheel(0, -120)
    _paint_frame(page)
    # A wider window turns the stage to landscape.
    page.set_viewport_size({"width": 2400, "height": 900})
    playwright.expect(map_host).to_have_attribute("data-pm-packed", "landscape")
    # The map goes to the page's place: the card's middle 0.3 of the way down the stage, where the map puts a
    # statement's card.
    page.wait_for_function("""() => {
        const card = document.querySelector('.bp-whole-map .pm-result.pm-selected[data-result="algebra/result"]');
        const stage = document.querySelector('.bp-whole-map .pm-stage > svg').getBoundingClientRect();
        const box = card && card.getBoundingClientRect();
        return Boolean(box) && Math.abs(box.left + box.width / 2 - stage.left - stage.width / 2) < 2 &&
          Math.abs(box.top + box.height / 2 - stage.top - stage.height * 0.3) < 2;
    }""")
    now, stage = card.bounding_box(), canvas.bounding_box()
    assert now is not None and stage is not None
    assert now["x"] + now["width"] / 2 == pytest.approx(stage["x"] + stage["width"] / 2, abs=2), (now, stage)
    assert now["y"] + now["height"] / 2 == pytest.approx(stage["y"] + stage["height"] * 0.3, abs=2), (now, stage)


def test_a_drag_that_turns_the_stage_keeps_the_selected_card_below_the_pinned_title(desktop_page: object, site_url: str) -> None:
    """Kept clear of the stage's top edge alone, a card the reader had moved under the pinned title would stay under it."""
    page = _open_site(desktop_page, site_url, _STATEMENT_PAGE)
    _shut_contents(page)
    map_host = page.locator(".bp-whole-map")
    playwright.expect(map_host).to_have_attribute("data-pm-packed", "portrait")
    card, canvas = _map_card(page, "algebra/result"), page.locator(".bp-whole-map .pm-stage > svg")
    stage, start = canvas.bounding_box(), card.bounding_box()
    assert stage is not None and start is not None
    # Moved up until its top is under the part's pinned title.
    page.mouse.move(stage["x"] + stage["width"] / 2, stage["y"] + stage["height"] / 2)
    page.mouse.wheel(0, start["y"] - stage["y"] - 20)
    _paint_frame(page)
    playwright.expect(map_host.locator(".pm-pin")).to_be_visible()
    raised = card.bounding_box()
    assert raised is not None and raised["y"] < stage["y"] + 30, (raised, stage)
    _widen_the_map(page)
    # Let go, it shows below the title, as wide as it was, moved down only as far as that takes.
    now, stage = card.bounding_box(), canvas.bounding_box()
    assert now is not None and stage is not None and now["width"] == pytest.approx(raised["width"], abs=1)
    # Below the title's 44px and 8px more, less the 1.25px of the selected card's outline above its box.
    assert now["y"] == pytest.approx(stage["y"] + 44 + 8 - 1.25, abs=1.5), (now, stage)


def test_a_drag_that_turns_the_stage_keeps_the_selected_card_below_a_title_that_pins_only_then(
    desktop_page: object, site_url: str,
) -> None:
    """On a landscape stage Algebra's two cards share a row below its title. Moved up until Algebra's top is just above
    the stage, the title still shows, unpinned, and the card's top is under where it would pin. The portrait packing
    sets Base above the held card, so Algebra's title pins. Judged before the repack, the title took no room, and the
    card stayed under it."""
    page = desktop_page
    _landscape_statement_page(page, site_url)
    map_host = page.locator(".bp-whole-map")
    map_host.get_by_role("button", name="Zoom out").click()
    _paint_frame(page)
    card, canvas = _map_card(page, "algebra/result"), map_host.locator(".pm-stage > svg")
    stage = canvas.bounding_box()
    part = map_host.locator('.pm-part[data-part="algebra"] > rect:first-child').bounding_box()
    assert stage is not None and part is not None
    page.mouse.move(stage["x"] + stage["width"] / 2, stage["y"] + stage["height"] / 2)
    page.mouse.wheel(0, part["y"] - stage["y"] + 4)
    _paint_frame(page)
    playwright.expect(map_host.locator(".pm-pin")).to_be_hidden()
    raised = card.bounding_box()
    assert raised is not None and raised["y"] < stage["y"] + 38, (raised, stage)
    body = page.locator(".bp-dag-body").bounding_box()
    assert body is not None
    _drag(page, page.get_by_role("separator", name="Resize the reading pane"), body["x"] + 500)
    playwright.expect(map_host).to_have_attribute("data-pm-packed", "portrait")
    playwright.expect(map_host.locator(".pm-pin")).to_be_visible()
    # Let go, it shows below the title, as wide as it was: 44px and 8px more, less its outline's 1.25px above its box.
    now, stage = card.bounding_box(), canvas.bounding_box()
    assert now is not None and stage is not None and now["width"] == pytest.approx(raised["width"], abs=1)
    assert now["y"] == pytest.approx(stage["y"] + 44 + 8 - 1.25, abs=1), (now, stage)


def test_a_contents_drag_keeps_the_map_where_it_is_on_the_page_even_as_contents_shuts(
    desktop_page: object, site_url: str,
) -> None:
    page = _open_site(desktop_page, site_url, _STATEMENT_PAGE)
    card = _map_card(page, "algebra/result")
    start, body = card.bounding_box(), page.locator(".bp-dag-body").bounding_box()
    grip = page.get_by_role("separator", name="Resize Contents").bounding_box()
    assert start is not None and body is not None and grip is not None
    y = grip["y"] + grip["height"] / 2
    page.mouse.move(grip["x"] + grip["width"] / 2, y)
    page.mouse.down()
    try:
        # Narrower, then shut while the drag goes on: the stage grows leftwards, and the card stays put.
        for x, topics in ((170, 170), (60, 0)):
            page.mouse.move(body["x"] + x, y, steps=4)
            _paint_frame(page)
            assert _widths(page)["topics"] == pytest.approx(topics, abs=2)
            _still(card, start)
    finally:
        page.mouse.up()
    for _ in range(4):
        page.wait_for_timeout(250)
        _paint_frame(page)
        _still(card, start)


def test_the_readers_splitter_dragged_across_the_map_shuts_it_then_contents_and_opens_them_on_the_way_back(
    desktop_page: object, site_url: str,
) -> None:
    """A pane dragged "all the way" shuts while the drag goes on, not when the pointer is let go, and opens again if the
    drag comes back; dragged across the map, the reader takes its room and then Contents'."""
    page = _open_site(desktop_page, site_url, _STATEMENT_PAGE)
    start, body = _widths(page), page.locator(".bp-dag-body").bounding_box()
    grip = page.get_by_role("separator", name="Resize the reading pane").bounding_box()
    assert body is not None and grip is not None
    y = grip["y"] + grip["height"] / 2

    def to(x: float) -> dict[str, float]:
        page.mouse.move(body["x"] + x, y, steps=4)
        _paint_frame(page)
        return _widths(page)

    page.mouse.move(grip["x"] + grip["width"] / 2, y)
    page.mouse.down()
    try:
        # The map keeps 160px while it would have 120px or more beside Contents...
        assert to(start["topics"] + 150)["map"] == pytest.approx(160, abs=2)
        assert to(start["topics"] + 125)["map"] == pytest.approx(160, abs=2)
        # ...and under 120px it shuts, the reader taking all the room beside Contents.
        shut = to(start["topics"] + 100)
        assert shut["map"] == 0 and shut["topics"] == pytest.approx(start["topics"], abs=2)
        assert shut["reading"] == pytest.approx(start["body"] - start["topics"], abs=2)
        # Within 120px of the body's left edge Contents shuts too, and the reader fills the body.
        assert to(125)["topics"] == pytest.approx(start["topics"], abs=2)
        whole = to(110)
        assert whole["topics"] == 0 and whole["map"] == 0 and whole["reading"] == pytest.approx(start["body"], abs=2)
        playwright.expect(page.get_by_role("separator", name="Resize the reading pane")).to_be_focused()
        # On the way back Contents opens past 120px, then the map once it would have 120px.
        back = to(140)
        assert back["topics"] == pytest.approx(start["topics"], abs=2) and back["map"] == 0
        assert to(start["topics"] + 150)["map"] == pytest.approx(160, abs=2)
        # The reader shuts under 260px and opens again, in the same drag.
        assert to(start["body"] - 265)["reading"] == pytest.approx(300, abs=2)
        assert to(start["body"] - 200)["reading"] == 0
        assert to(start["body"] - 400)["reading"] == pytest.approx(400, abs=2)
    finally:
        page.mouse.up()
    _paint_frame(page)
    assert _widths(page)["reading"] == pytest.approx(400, abs=2)
    # The splitter kept the focus throughout, though its pane shut and opened under it.
    playwright.expect(page.get_by_role("separator", name="Resize the reading pane")).to_be_focused()
    playwright.expect(page.get_by_role("button", name="Show the map")).to_be_hidden()
    # Contents, too, shuts under 120px while dragged, and opens again.
    grip = page.get_by_role("separator", name="Resize Contents").bounding_box()
    assert grip is not None
    page.mouse.move(grip["x"] + grip["width"] / 2, y)
    page.mouse.down()
    try:
        assert to(110)["topics"] == 0
        assert to(300)["topics"] == pytest.approx(300, abs=2)
    finally:
        page.mouse.up()


def test_a_map_a_drag_shut_opens_again_where_the_page_puts_it(desktop_page: object, site_url: str) -> None:
    """Not where the camera was left when the map was last seen, 160px wide."""
    page = _open_site(desktop_page, site_url, _STATEMENT_PAGE)
    card = _map_card(page, "algebra/result")
    fresh, start, body = card.bounding_box(), _widths(page), page.locator(".bp-dag-body").bounding_box()
    assert fresh is not None and body is not None
    _drag(page, page.get_by_role("separator", name="Resize the reading pane"), body["x"] + start["topics"] + 40)
    assert _widths(page)["map"] == 0
    page.get_by_role("button", name="Show the map").click()
    assert _widths(page)["map"] == pytest.approx(start["map"], abs=2)
    _map_card(page, "algebra/result")
    _still(card, fresh)
    # Shut by a drag and opened by one, it goes to the page's place as it opens, and letting go moves nothing.
    reading = page.get_by_role("separator", name="Resize the reading pane")
    _drag(page, reading, body["x"] + start["topics"] + 40)
    grip = reading.bounding_box()
    assert grip is not None
    page.mouse.move(grip["x"] + grip["width"] / 2, grip["y"] + grip["height"] / 2)
    page.mouse.down()
    try:
        # Opened wider than it was, so a map that went back to the page's place when let go would move.
        page.mouse.move(body["x"] + start["topics"] + start["map"] + 150, grip["y"] + grip["height"] / 2, steps=8)
        playwright.expect(card).to_be_visible()
        _paint_frame(page)
        held = card.bounding_box()
    finally:
        page.mouse.up()
    for _ in range(3):
        page.wait_for_timeout(250)
        _paint_frame(page)
        _still(card, held)


def test_a_map_shut_when_the_page_opened_is_packed_for_the_stage_a_drag_leaves_it(
    desktop_page: object, site_url: str,
) -> None:
    """It was packed for the 160px it opened at, one tall column, and before that drawn for a stage 1px wide."""
    page = _open_site(desktop_page, site_url, _STATEMENT_PAGE)
    usual = _widths(page)
    reading = page.get_by_role("separator", name="Resize the reading pane")
    reading.focus()
    page.keyboard.press("End")
    page.reload()
    page.locator(".bp-dag-integrated .bp-whole-map .pm-app").wait_for(state="attached")
    playwright.expect(page.locator(".bp-reading-body > .bp-reading-source")).to_have_count(1)
    start, body, grip = _widths(page), page.locator(".bp-dag-body").bounding_box(), reading.bounding_box()
    assert start["map"] == 0 and body is not None and grip is not None
    map_host, card = page.locator(".bp-whole-map"), page.locator('.bp-whole-map .pm-result.pm-selected[data-result="algebra/result"]')
    y = grip["y"] + grip["height"] / 2
    page.mouse.move(grip["x"] + grip["width"] / 2, y)
    page.mouse.down()
    try:
        # Dragged back to its usual place, the map stays blank until the drag ends.
        page.mouse.move(body["x"] + usual["topics"] + usual["map"], y, steps=8)
        _paint_frame(page)
        playwright.expect(map_host.locator(".pm-part")).to_have_count(0)
    finally:
        page.mouse.up()
    # Let go, it shows the page's place at once and stays there.
    playwright.expect(card).to_be_visible()
    _paint_frame(page)
    held = card.bounding_box()
    for _ in range(3):
        page.wait_for_timeout(250)
        _paint_frame(page)
        _still(card, held)
    # Packed for the stage the drag left, the whole project fits it, as it does from the Map tab.
    map_host.get_by_role("button", name="Whole project").click()
    page.wait_for_timeout(800)
    _assert_inside(_whole_view(page))


def test_the_reader_keeps_its_place_as_the_map_shuts_and_shows(desktop_page: object, site_url: str) -> None:
    """The map's tab, End, and Delete while it was shut left the block at the reader's top 115-280px away."""
    page = _open_site(desktop_page, site_url, _STATEMENT_PAGE)
    # Paragraphs enough to scroll, which this fixture's chapter lacks, and one at the reader's top with text above it
    # that reflows as the reader widens or narrows.
    page.evaluate("""() => { const body = document.querySelector('.bp-reading-body'), source = body.querySelector('.bp-reading-source');
      for (let i = 0; i < 40; i++) {
        const paragraph = document.createElement('p');
        paragraph.textContent = 'A line of text that wraps at every width the reader takes. '.repeat(8);
        source.append(paragraph);
      }
      window.__mark = source.children[source.children.length - 25];
      body.scrollTop += window.__mark.getBoundingClientRect().top - body.getBoundingClientRect().top; }""")
    offset = """() => window.__mark.getBoundingClientRect().top - document.querySelector('.bp-reading-body').getBoundingClientRect().top"""
    start = page.evaluate(offset)
    assert page.evaluate("() => document.querySelector('.bp-reading-body').scrollTop") > 0
    tall = page.evaluate("() => window.__mark.offsetHeight")
    reading = page.get_by_role("separator", name="Resize the reading pane")
    reading.focus()
    for step in ("End", "tab", "End", "Delete"):
        if step == "tab":
            page.get_by_role("button", name="Show the map").click()
        else:
            reading.press(step)
        _paint_frame(page)
        assert page.evaluate(offset) == pytest.approx(start, abs=2), step
        if step == "End":
            # The text did reflow: the paragraph at the top is shorter in the wider reader.
            assert page.evaluate("() => window.__mark.offsetHeight") < tall
    assert _widths(page)["map"] > 160


def test_beside_a_list_the_readers_splitter_stops_where_the_list_keeps_160px(desktop_page: object, site_url: str) -> None:
    """Only the map shuts: a drag that would have shut it beside a list sprang the reader back to where it began."""
    page = _open_site(desktop_page, site_url, _STATEMENT_PAGE)
    _browse_contents(page, "Statements in this section")
    start, body = _widths(page), page.locator(".bp-dag-body").bounding_box()
    assert body is not None
    splitter = page.get_by_role("separator", name="Resize the reading pane")
    _drag(page, splitter, body["x"] + start["topics"] + 100)
    assert _widths(page)["reading"] == pytest.approx(start["body"] - start["topics"] - 160, abs=2)
    assert abs(int(splitter.get_attribute("aria-valuemax")) - 100 * (start["body"] - start["topics"] - 160) / start["body"]) <= 1


def test_a_stored_map_and_reader_both_shut_keep_the_map(desktop_page: object, site_url: str) -> None:
    page = desktop_page
    page.add_init_script("localStorage.setItem('autoform:book-panes:v1:/', JSON.stringify({mapHidden: true, readingHidden: true}))")
    _open_site(page, site_url, _STATEMENT_PAGE)
    page.get_by_role("button", name="Show the reading pane").click()
    _paint_frame(page)
    assert _widths(page)["map"] > 158


def test_a_shut_map_leaves_a_tab_that_holds_on_the_next_page_and_brings_the_map_back_beside_the_reader(
    desktop_page: object, site_url: str,
) -> None:
    page = _open_site(desktop_page, site_url, _STATEMENT_PAGE)
    reading = page.get_by_role("separator", name="Resize the reading pane")
    start, body = _widths(page), page.locator(".bp-dag-body").bounding_box()
    assert body is not None
    # Focus in the map moves to the map's tab when the map shuts: here End reaches the splitter while the map has focus.
    page.locator('.bp-whole-map svg[tabindex="0"]').focus()
    reading.dispatch_event("keydown", {"key": "End"})
    tab = page.get_by_role("button", name="Show the map")
    playwright.expect(tab).to_be_focused()
    # The shut map's tools, which its zero-width column would leave over the reader's edge, are hidden with it.
    playwright.expect(page.locator(".bp-whole-map .pm-tools button").first).to_be_hidden()
    shut = _widths(page)
    assert shut["map"] == 0 and shut["reading"] == pytest.approx(start["body"] - start["topics"], abs=2)
    playwright.expect(page.get_by_role("separator", name="Resize Contents")).to_be_hidden()
    # Dragged on to the body's edge, Contents shuts too. Both tabs stand at the reader's edge, the map's above, and the
    # article keeps clear of them, its lines held to 880px.
    _drag(page, reading, body["x"] + 40)
    assert _widths(page)["reading"] == pytest.approx(start["body"], abs=2)
    topics_tab = page.get_by_role("button", name="Show Contents")
    for control in (tab, topics_tab):
        _assert_hit(page, control)
    assert page.evaluate("""() => {
      const box = selector => document.querySelector(selector).getBoundingClientRect();
      const map = box('.bp-dag-pane-tab-map'), topics = box('.bp-dag-pane-tab-topics'), reader = box('.bp-reading-pane');
      const text = box('.bp-reading-body > .bp-reading-source');
      return map.bottom <= topics.top && Math.abs(map.left - reader.left) <= 1 && Math.abs(topics.left - reader.left) <= 1 &&
        text.left >= Math.max(map.right, topics.right) + 8 && Math.abs(text.width - 880) <= 1;
    }""")
    # The choice holds on the next page, which opens with the map shut.
    page.goto(f"{site_url}/dependencies/chapters/topology.html#node=topology%2Fresult")
    page.locator(".bp-dag-integrated .bp-whole-map .pm-app").wait_for(state="attached")
    playwright.expect(page.locator(".bp-reading-body > .bp-reading-source")).to_have_count(1)
    again = _widths(page)
    assert again["map"] == 0 and again["topics"] == 0 and again["reading"] == pytest.approx(start["body"], abs=2)
    # The shut map's cards and zoom buttons are out of the Tab order.
    playwright.expect(page.locator(".bp-whole-map .pm-tools button").first).to_be_hidden()
    # The tab brings the map back beside the reader at the reader's earlier width, and the reader's edge takes focus.
    tab.click()
    playwright.expect(reading).to_be_focused()
    back = _widths(page)
    assert back["reading"] == pytest.approx(start["reading"], abs=2) and back["map"] > 160
    # Keys: End shuts the map; Right opens it again at 160px beside the reader's widest, and Left past that widest shuts it,
    # as End does. Enter hides the reader and shows the map, and Delete puts the reader back at its usual width.
    page.keyboard.press("End")
    _paint_frame(page)
    assert _widths(page)["map"] == 0
    page.keyboard.press("ArrowRight")
    _paint_frame(page)
    assert _widths(page)["map"] == pytest.approx(160, abs=2)
    page.keyboard.press("ArrowLeft")
    _paint_frame(page)
    assert _widths(page)["map"] == 0
    page.keyboard.press("Enter")
    playwright.expect(page.locator(".bp-reading-pane")).to_be_hidden()
    playwright.expect(page.get_by_role("button", name="Show the reading pane")).to_be_focused()
    assert _widths(page)["map"] == pytest.approx(start["body"], abs=2)
    # The reader shown again leaves the map shown, as Map only does when it is let go.
    page.get_by_role("button", name="Show the reading pane").click()
    _paint_frame(page)
    assert _widths(page)["map"] > 158
    page.keyboard.press("End")
    page.keyboard.press("Delete")
    _paint_frame(page)
    usual = _widths(page)
    assert usual["map"] > 160 and usual["reading"] == pytest.approx(max(360, 0.39 * usual["body"]), abs=2)
    page.keyboard.press("End")
    for _ in range(2):
        page.get_by_role("button", name="Map only").click()
    _paint_frame(page)
    assert _widths(page)["map"] > 158


def test_contents_back_beside_a_shut_map_gives_the_focus_to_the_readers_splitter(desktop_page: object, site_url: str) -> None:
    """Contents' own splitter waits for the map, so the focus went to a sheet handle a wide page doesn't show."""
    page = _open_site(desktop_page, site_url, _STATEMENT_PAGE)
    reading, body = page.get_by_role("separator", name="Resize the reading pane"), page.locator(".bp-dag-body").bounding_box()
    assert body is not None
    _drag(page, reading, body["x"] + 40)
    assert _widths(page)["topics"] == 0 and _widths(page)["map"] == 0
    page.get_by_role("button", name="Show Contents").focus()
    page.keyboard.press("Enter")
    playwright.expect(page.locator(".bp-dag-navigation")).to_be_visible()
    playwright.expect(reading).to_be_focused()


def test_between_721_and_1100px_the_readers_splitter_shuts_the_map_and_the_reader_fills_the_body(
    desktop_page: object, site_url: str,
) -> None:
    page = desktop_page
    page.set_viewport_size({"width": 900, "height": 800})
    _open_site(page, site_url, _STATEMENT_PAGE)
    full, body = _widths(page), page.locator(".bp-dag-body").bounding_box()
    assert body is not None
    _drag(page, page.get_by_role("separator", name="Resize the reading pane"), body["x"] + 40)
    shut = _widths(page)
    assert shut["map"] == 0 and shut["reading"] == pytest.approx(full["body"], abs=2)
    # The article keeps clear of the map's tab, though the reader is too narrow to centre its lines.
    assert page.evaluate("""() => document.querySelector('.bp-reading-body > .bp-reading-source').getBoundingClientRect().left >=
      document.querySelector('.bp-dag-pane-tab-map').getBoundingClientRect().right + 8""")
    # The drawer still opens over the reader.
    toggle = page.get_by_role("button", name="Contents", exact=True)
    toggle.click()
    playwright.expect(page.locator(".bp-dag-navigation")).to_be_visible()
    toggle.click()
    page.get_by_role("button", name="Show the map").click()
    assert _widths(page)["map"] == pytest.approx(full["map"], abs=2)


def _whole_view(page: object) -> dict[str, list[float]]:
    """The map's stage, and the box its parts fill, on the page."""
    return page.evaluate("""() => {
      const box = node => { const b = node.getBoundingClientRect(); return [b.left, b.top, b.right, b.bottom]; };
      const parts = [...document.querySelectorAll('.bp-whole-map .pm-part > rect')].map(box);
      return {stage: box(document.querySelector('.bp-whole-map .pm-stage > svg')),
        parts: [Math.min(...parts.map(b => b[0])), Math.min(...parts.map(b => b[1])),
                Math.max(...parts.map(b => b[2])), Math.max(...parts.map(b => b[3]))]};
    }""")


def _assert_inside(view: dict[str, list[float]]) -> None:
    stage, parts = view["stage"], view["parts"]
    assert parts[0] >= stage[0] - 1.5 and parts[2] <= stage[2] + 1.5, view
    assert parts[1] >= stage[1] - 1.5 and parts[3] <= stage[3] + 1.5, view


def test_the_whole_project_stays_fitted_while_the_reader_is_dragged_and_nothing_flies_when_let_go(
    desktop_page: object, site_url: str,
) -> None:
    """The map refitted the whole project with a flight once a drag ended, which looked like a jump."""
    page = desktop_page
    # Short enough that the drag turns the stage from portrait to landscape.
    page.set_viewport_size({"width": 1280, "height": 700})
    _open_site(page, site_url, _STATEMENT_PAGE)
    whole = page.locator(".bp-whole-map").get_by_role("button", name="Whole project")
    whole.click()
    page.wait_for_timeout(800)
    playwright.expect(page.locator(".bp-whole-map")).to_have_attribute("data-pm-packed", "portrait")
    start = _whole_view(page)
    grip = page.get_by_role("separator", name="Resize the reading pane").bounding_box()
    assert grip is not None
    x, y = grip["x"] + grip["width"] / 2, grip["y"] + grip["height"] / 2
    page.mouse.move(x, y)
    page.mouse.down()
    try:
        # The stage narrows by 200px, then grows 200px past where it began, wider than the shape the world was packed
        # for: at each step the whole project stays inside it.
        for dx in (-50, -100, -150, -200, -100, 0, 100, 200):
            page.mouse.move(x + dx, y, steps=2)
            _paint_frame(page)
            view = _whole_view(page)
            _assert_inside(view)
            if dx == -200:
                assert view["parts"][2] - view["parts"][0] < start["parts"][2] - start["parts"][0] - 20, (start, view)
    finally:
        page.mouse.up()
    # Let go on a stage turned landscape, the world is repacked for it and fitted again, at once: drawn by the next frame.
    assert page.locator(".bp-whole-map").get_attribute("data-pm-packed") == "landscape"
    _paint_frame(page)
    held = _whole_view(page)
    _assert_inside(held)
    for _ in range(4):
        page.wait_for_timeout(250)
        assert _whole_view(page) == pytest.approx(held, abs=1)
    # It was the whole project's own fit: asking for the whole project again moves nothing.
    whole.click()
    page.wait_for_timeout(800)
    assert _whole_view(page) == pytest.approx(held, abs=1.5)


def test_a_zoom_straight_after_a_drag_that_turned_the_whole_project_holds(desktop_page: object, site_url: str) -> None:
    """The drag's last resize can reach the map in the same frame as the release. Refitting the whole project then, with a
    flight, would undo a zoom made in the next half second."""
    page = desktop_page
    page.set_viewport_size({"width": 1280, "height": 700})
    _open_site(page, site_url, _STATEMENT_PAGE)
    map_host = page.locator(".bp-whole-map")
    map_host.get_by_role("button", name="Whole project").click()
    page.wait_for_timeout(800)
    playwright.expect(map_host).to_have_attribute("data-pm-packed", "portrait")
    grip, body = page.get_by_role("separator", name="Resize the reading pane").bounding_box(), page.locator(".bp-dag-body").bounding_box()
    assert grip is not None and body is not None
    y = grip["y"] + grip["height"] / 2
    page.mouse.move(grip["x"] + grip["width"] / 2, y)
    page.mouse.down()
    try:
        page.mouse.move(grip["x"] + 100, y, steps=4)
        _paint_frame(page)
        # The last step and the release come in one frame, so the stage's last resize reaches the map after the drag ends.
        page.evaluate("""([x, y]) => { const bar = document.querySelector('[aria-label="Resize the reading pane"]');
          for (const type of ['pointermove', 'pointerup']) bar.dispatchEvent(new PointerEvent(type, {clientX: x, clientY: y})); }""",
            [body["x"] + body["width"] - 300, y])
    finally:
        page.mouse.up()
    playwright.expect(map_host).to_have_attribute("data-pm-packed", "landscape")
    _paint_frame(page)
    held = _whole_view(page)
    map_host.get_by_role("button", name="Zoom in").click()
    page.wait_for_timeout(700)
    zoomed = _whole_view(page)
    assert zoomed["parts"][2] - zoomed["parts"][0] == pytest.approx(2 * (held["parts"][2] - held["parts"][0]), abs=2)


def test_a_drag_during_the_whole_projects_flight_takes_over_from_it(desktop_page: object, site_url: str) -> None:
    """A flight under way kept flying to where it was headed, worked out for the stage before the drag."""
    page = _open_site(desktop_page, site_url, _STATEMENT_PAGE)
    page.locator('.bp-whole-map svg[tabindex="0"]').focus()
    for _ in range(3):
        page.keyboard.press("+")
    page.wait_for_timeout(300)
    grip = page.get_by_role("separator", name="Resize the reading pane").bounding_box()
    assert grip is not None
    x, y = grip["x"] + grip["width"] / 2, grip["y"] + grip["height"] / 2
    # The whole project is a flight away; the drag begins while it is under way.
    page.locator(".bp-whole-map").get_by_role("button", name="Whole project").click()
    page.mouse.move(x, y)
    page.mouse.down()
    try:
        page.mouse.move(x - 120, y, steps=2)
        page.wait_for_timeout(800)
        _paint_frame(page)
        _assert_inside(_whole_view(page))
    finally:
        page.mouse.up()
    held = _whole_view(page)
    page.wait_for_timeout(600)
    assert _whole_view(page) == pytest.approx(held, abs=1)


def test_a_shut_maps_breadcrumb_still_refolds_to_its_width(desktop_page: object, site_url: str) -> None:
    """The trail refolded only when the map's stage changed size, and a shut map's stage never does. Both widths are
    wide layouts, so nothing but the trail's own width changes."""
    page = _open_site(desktop_page, site_url, _STATEMENT_PAGE)
    page.get_by_role("separator", name="Resize the reading pane").focus()
    page.keyboard.press("End")
    _paint_frame(page)
    assert _widths(page)["map"] == 0
    trail = page.locator(".bp-dag-breadcrumb")
    for width in (1180, 1280):
        trail.evaluate("node => { window.__trail = node.firstElementChild; }")
        page.set_viewport_size({"width": width, "height": 900})
        page.wait_for_function("() => document.querySelector('.bp-dag-breadcrumb').firstElementChild !== window.__trail")
        _paint_frame(page)
        assert _widths(page)["map"] == 0
        assert page.locator(".bp-dag-head").evaluate("head => head.scrollWidth <= head.clientWidth + 1")


def test_back_to_map_brings_a_shut_map_back_and_gives_it_the_focus(desktop_page: object, site_url: str) -> None:
    """The map shut, the statements listed, then Back to map: it went back to a stage with no room."""
    page = _open_site(desktop_page, site_url, _STATEMENT_PAGE)
    page.get_by_role("separator", name="Resize the reading pane").focus()
    page.keyboard.press("End")
    _paint_frame(page)
    assert _widths(page)["map"] == 0
    _browse_contents(page, "Statements in this section")
    page.get_by_role("button", name="Back to map").click()
    page.wait_for_function("() => document.querySelector('.bp-whole-map').contains(document.activeElement)")
    assert _widths(page)["map"] > 160
    playwright.expect(page.get_by_role("button", name="Show the map")).to_be_hidden()


def test_back_and_forward_return_the_focus_to_a_shut_maps_tab(desktop_page: object, site_url: str) -> None:
    """The tab stands for the shut map, so a page left with the tab focused gets it back."""
    page = _open_site(desktop_page, site_url, _STATEMENT_PAGE)
    first, base = page.url, _site_route(page, site_url, "algebra/base")
    card = page.locator('.bp-reading-body .bp-thmwrapper[data-autoform-node-id="algebra/base"]')
    card.get_by_role("link", name=re.compile(r"^Link to ")).click()
    page.wait_for_url(base)
    # The address changes before the book finishes the move, which ends by focusing the statement's heading: a splitter
    # focused before then loses its End to the heading, and the map stays open.
    busy = "() => document.querySelector('.bp-dag-integrated').getAttribute('aria-busy') !== 'true'"
    page.wait_for_function(busy)
    page.get_by_role("separator", name="Resize the reading pane").focus()
    page.keyboard.press("End")
    tab = page.get_by_role("button", name="Show the map")
    tab.focus()
    playwright.expect(tab).to_be_focused()
    page.go_back()
    page.wait_for_url(first)
    page.wait_for_function(busy)
    page.go_forward()
    page.wait_for_url(base)
    page.wait_for_function(busy)
    playwright.expect(tab).to_be_focused()


def test_published_explorer_controls_keep_their_own_styles_under_material(
    desktop_page: object, site_url: str
) -> None:
    """Controls and reading typography retain their own roles beneath Material's generic typeset rules."""
    page = _open_site(desktop_page, site_url, "dependencies/chapters/algebra.html")
    summary = page.locator(".bp-dag-filter-summary")
    assert summary.evaluate(
        "element => {const s=getComputedStyle(element);return [element.tagName,s.display,s.borderLeftWidth,s.borderRightWidth];}"
    ) == ["BUTTON", "flex", "1px", "1px"]
    page.locator(".bp-dag-search").fill("Result")
    results = page.locator(".bp-dag-results")
    results.wait_for()
    assert results.evaluate("element => getComputedStyle(element).listStyleType") == "none"
    assert results.locator("li").first.evaluate("element => getComputedStyle(element).marginLeft") == "0px"
    rail = page.locator(".bp-dag-navigation-list")
    assert rail.evaluate("element => getComputedStyle(element).listStyleType") == "none"
    assert rail.evaluate("element => getComputedStyle(element).display") == "grid"
    assert rail.locator("li").first.evaluate("element => getComputedStyle(element).marginLeft") == "0px"
    heading = page.locator(".bp-reading-body h1")
    playwright.expect(heading).to_have_css("font-weight", "700")
    assert heading.evaluate("element => parseFloat(getComputedStyle(element).fontSize)") >= 22
    page.set_viewport_size({"width": 390, "height": 844})
    _paint_frame(page)
    crumbs = page.locator(".bp-dag-breadcrumb li")
    assert crumbs.count() >= 2
    # Resizing intentionally refolds this trail. Measure one native DOM
    # generation, not separate nth locators across that replacement.
    boxes = crumbs.evaluate_all("nodes=>nodes.map(node=>{const r=node.getBoundingClientRect();return {y:r.y,width:r.width,height:r.height};})")
    assert len(boxes) >= 2 and all(box["width"] > 0 and box["height"] > 0 for box in boxes)
    assert len({round(box["y"]) for box in boxes}) == 1
    assert page.locator(".bp-dag-head").evaluate("head => head.scrollWidth <= head.clientWidth + 1")


def test_a_reading_pane_table_keeps_its_words_whole(desktop_page: object, site_url: str) -> None:
    """The pane breaks a long word anywhere, so a table squeezed into it broke its headers mid-word ("Dependen t")."""
    page = _open_site(desktop_page, site_url, "dependencies/chapters/algebra.html#node=algebra%2Fresult")
    headers, path = page.locator(".bp-reading-body > .bp-reading-source").evaluate("""source => {
      const table = html => { const node = source.appendChild(document.createElement('table')); node.innerHTML = html; return node; };
      const words = ['Dependent', 'Unwitnessed', 'Disposition', 'Statement', 'Reference', 'Coverage', 'Evidence'];
      const wide = table('<tr>' + words.map(word => '<th>' + word + '</th>').join('') + '</tr>');
      const named = table('<tr><td><code>Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Point.toAffineLiftZeroEquivOfIsUnit</code></td></tr>');
      const lines = node => {
        const range = document.createRange(); range.selectNodeContents(node);
        return new Set(Array.from(range.getClientRects(), rect => Math.round(rect.top))).size;
      };
      return [Array.from(wide.querySelectorAll('th'), lines), lines(named.querySelector('code'))];
    }""")
    # Seven headers don't fit the pane: each keeps its line, and the table scrolls instead.
    assert headers == [1] * 7
    # Material breaks code anywhere, so a long name in a cell doesn't widen its table past the pane.
    assert path > 1


def _assert_site_chrome_is_reachable(page: object) -> None:
    """The header and heading are visible, and each is the element a click would hit."""
    for chrome in (
        page.locator(".md-header"),
        page.get_by_role("heading", level=1),
    ):
        playwright.expect(chrome).to_be_visible()
        chrome.click(trial=True, timeout=5_000)


def test_a_published_app_page_without_script_keeps_the_site_chrome(webkit_browser: object, site_url: str) -> None:
    """Canonical complete mathematics and native book links remain usable without enhancement."""
    with _page(webkit_browser, java_script_enabled=False) as page:
        _offline(page, site_url)
        page.goto(_site_route(page, site_url, "algebra"))
        loading = page.locator(".bp-dag-loading")
        playwright.expect(loading).to_be_attached()
        playwright.expect(loading).to_be_hidden()
        playwright.expect(page.locator('.bp-reading-source .bp-thmwrapper[data-autoform-node-id="algebra/result"]')).to_contain_text(
            "The main result."
        )
        _assert_site_chrome_is_reachable(page)
        playwright.expect(page.locator(".bp-dag-integrated:not(.bp-book-frame)")).to_have_count(0)
        playwright.expect(page.locator(".bp-book-frame")).to_be_hidden()
        # Without JavaScript, a legacy entrance refreshes to its canonical page.
        page.goto(f"{site_url}/dependencies/chapters/algebra.html")
        page.wait_for_url(_site_route(page, site_url, "algebra"))
        playwright.expect(page.locator('.bp-reading-source .bp-thmwrapper[data-autoform-node-id="algebra/result"]')).to_contain_text(
            "The main result."
        )


def test_a_published_chapter_explorer_links_its_textbook_chapter_and_keeps_its_heading(
    desktop_page: object, site_url: str
) -> None:
    """The canonical mathematical page is already the reader; Home is navigation, not a second self-link."""
    page = _open_site(desktop_page, site_url, "dependencies/chapters/algebra.html")
    assert page.url == _site_route(page, site_url, "algebra")
    library = page.locator(".bp-dag-book")
    playwright.expect(library).to_have_attribute("href", site_url + "/index.html")
    playwright.expect(library).to_have_text("Home")
    _assert_hit(page, library)
    playwright.expect(page.get_by_role("heading", level=1)).to_have_count(1)
    playwright.expect(page.get_by_role("heading", level=1)).to_have_text("Algebra")
    _reading_card(page, "algebra/base")
    playwright.expect(_reading_card(page, "algebra/result")).to_contain_text("The main result.")


def test_global_command_k_opens_landing_search_while_unfocused_slash_stays_native(desktop_page: object, site_url: str) -> None:
    """Only the modified shortcut is global; slash requires explorer focus."""
    page = _open_site(desktop_page, site_url, "index.html")
    page.evaluate("() => {document.body.tabIndex=-1;document.body.focus();}")
    page.keyboard.press("/")
    assert page.evaluate("() => document.activeElement===document.body")
    page.keyboard.press("Control+K")
    playwright.expect(page.locator(".bp-dag-search")).to_be_focused()


def test_slash_inside_the_explorer_opens_its_search_but_an_input_keeps_its_keys(
    desktop_page: object, explorer_consumer: _ExplorerConsumer
) -> None:
    """Focus inside the explorer lets "/" open its search, but no shortcut takes a key from an input."""
    page = desktop_page
    _open_consumer(page, explorer_consumer)
    search, wrap = page.locator(".bp-dag-search"), page.locator(".bp-dag-search-wrap")
    playwright.expect(search).to_have_attribute("placeholder", "Search titles and Lean names")
    playwright.expect(search).not_to_have_attribute("aria-busy", "true")
    # The box draws a masked magnifier and a "/" key hint, which focus hides.
    assert "svg" in wrap.evaluate("element => getComputedStyle(element, '::before').webkitMaskImage")
    # The magnifier's ink keeps 3:1 against the field in both schemes.
    scheme = page.evaluate("document.body.dataset.mdColorScheme")
    for shown in ("default", "slate"):
        page.evaluate("scheme => document.body.dataset.mdColorScheme = scheme", shown)
        ink, field = wrap.evaluate("""wrap => [getComputedStyle(wrap, '::before').backgroundColor,
          getComputedStyle(wrap.querySelector('.bp-dag-search')).backgroundColor]""")
        assert _contrast(ink, field) >= 3, (shown, ink, field)
    page.evaluate("scheme => document.body.dataset.mdColorScheme = scheme", scheme)
    hint = "element => [getComputedStyle(element, '::after').content, getComputedStyle(element, '::after').display]"
    assert wrap.evaluate(hint) == ['"/"', "block"]
    map_view = page.locator(".bp-whole-map .pm-stage > svg")
    map_view.focus()
    playwright.expect(map_view).to_be_focused()
    page.keyboard.press("/")
    playwright.expect(search).to_be_focused()
    assert wrap.evaluate(hint)[1] == "none"
    page.locator(".bp-dag-filter-summary").click()
    status = page.locator(".bp-dag-filter-popover fieldset input[type=checkbox]").first
    status.focus()
    page.keyboard.press("Control+K")
    playwright.expect(status).to_be_focused()


def test_complete_reader_math_survives_navigation_and_paginated_authored_relations(
    desktop_page: object, marked_math_site_url: str, marked_math_runtime: object
) -> None:
    """Actual marked reader math survives navigation and more-than-50 authored relations with real readback."""
    from tests.ui.test_integrated_explorer_browser import _math_source, _routes

    page, site_url = desktop_page, marked_math_site_url
    documents: list[str] = []
    page.on("request", lambda request: documents.append(request.url) if request.resource_type == "document" else None)
    _routes(page, site_url, marked_math_runtime, graph_client=True)
    first = _site_route(page, site_url, "algebra/result")
    page.goto(first)
    _ready_site(page)
    page.evaluate("() => window.__mathReaderDocument = document")
    def full_math(node_id: str, count: int) -> object:
        assert page.evaluate("() => AutoformMath.refresh(document.querySelector('.bp-reading-body'))") is True
        card = _reading_card(page, node_id)
        # Generated formal-reference titles now have their own safe math.
        # These exact counts still describe the complete authored statement;
        # the reference-title native test independently checks its controls.
        playwright.expect(card.locator(".arithmatex:not(.bp-dependencies .arithmatex)")).to_have_count(count)
        playwright.expect(card.locator("mjx-container:not(.bp-dependencies mjx-container)")).to_have_count(count)
        playwright.expect(card.locator("mjx-merror, merror")).to_have_count(0)
        assert page.locator("[data-autoform-math-stage]").count() == 0
        return card
    card = full_math("algebra/result", 5)
    assert _math_source(page, card.locator("mjx-container").first) == r"L\neq\{0\}"
    assert "Final sentence of the complete statement." in card.inner_text()
    search = page.locator(".bp-dag-search")
    search.fill("topology/result")
    remote = page.locator('.bp-dag-result[data-result-id="topology/result"]')
    playwright.expect(remote).to_be_visible()
    remote.click()
    page.wait_for_url(_site_route(page, site_url, "topology/result"))
    remote_card = full_math("topology/result", 5)
    # The map selects the result's card, named for it, and its own relations open in place of a separate strip; on a
    # desktop the counts are the reader's, said once.
    playwright.expect(_map_card(page, "topology/result")).to_have_attribute("aria-label", re.compile(r"^Result, "))
    relations = remote_card.locator("details.bp-dependencies")
    playwright.expect(relations).to_have_attribute("open", "")
    playwright.expect(relations.locator("summary")).to_have_text("Uses 1 · Used by 55")
    playwright.expect(relations.locator("a.bp-ref")).to_have_count(56)
    last_id = "topology/later-54"
    index_response = page.request.get(f"{site_url}/dependencies/index.json", timeout=10_000)
    assert index_response.ok
    last_card = _reading_card(page, last_id)
    playwright.expect(last_card.locator(".bp-thmheading > .bp-thmtitle")).to_have_text("Later 54")
    last = _named_reference(relations, last_card, _site_route(page, site_url, last_id),
                            _reference_counts(_decoded_relations(index_response.json()), "topology/result", last_id))
    last.scroll_into_view_if_needed()
    _assert_hit(page, last)
    last.click()
    page.wait_for_url(_site_route(page, site_url, "topology/later-54"))
    last_card = full_math("topology/later-54", 1)
    assert _math_source(page, last_card.locator("mjx-container").first) == "0=0"
    assert page.evaluate("() => document === __mathReaderDocument")
    # The chapter-card fragment selects the initial statement in the client;
    # HTTP document requests never include URL fragments.
    assert documents == [urlsplit(first)._replace(fragment="").geturl()]


def test_authored_explorer_title_math_keeps_native_outline_see_also_and_breadcrumb_controls(
    desktop_page: object, marked_math_site_url: str, marked_math_runtime: object
) -> None:
    """Real published title parts and pinned CHTML keep code, focus, hrefs and native Enter intact."""
    from tests.ui.test_integrated_explorer_browser import _routes

    page, site_url = desktop_page, marked_math_site_url
    documents: list[str] = []
    page.on("request", lambda request: documents.append(request.url) if request.resource_type == "document" else None)
    _routes(page, site_url, marked_math_runtime, graph_client=True)
    first = _site_route(page, site_url, "algebra/title-target")
    scope_route = _site_route(page, site_url, "algebra")
    foundation_route = _site_route(page, site_url, "algebra/title-foundation")
    page.goto(first)
    _ready_site(page)
    # Wait for the actual optional layer's final reader refresh, not a timed
    # sleep that could race a replacement of otherwise-correct controls.
    playwright.expect(page.locator(".bp-reading-wiki-links h5").first).to_have_text("See also")
    outline = page.locator('.bp-dag-navigation-link[data-navigation-node-id="algebra"]')
    # The article links to the foundation, so the related title is its entry under "See also" at the article's end.
    related = page.locator('.bp-reading-wiki-list a[href="' + foundation_route + '"]')
    around = page.locator(".bp-reading-around")
    ancestor = page.locator(".bp-dag-breadcrumb a").filter(has=page.locator(".arithmatex"))
    playwright.expect(outline).to_have_attribute("href", scope_route)
    playwright.expect(related).to_have_attribute("href", foundation_route)
    playwright.expect(ancestor).to_have_attribute("href", scope_route)
    page.evaluate("""foundation => {
      window.__titleMathDocument=document;window.__titleMathClicks=0;
      window.__titleMathControls=[document.querySelector('[data-navigation-node-id="algebra"]'),
        Array.from(document.querySelectorAll('.bp-reading-wiki-list a')).find(node=>node.href===foundation),
        document.querySelector('.bp-dag-breadcrumb a:has(.arithmatex)')];
      // The reader takes a click on a link in the article before the link hears it, so count where the click begins.
      document.addEventListener('click',event=>{if(event.target.closest&&event.target.closest('a')===__titleMathControls[1])__titleMathClicks++;},true);
    }""", foundation_route)
    outline.focus()
    assert page.evaluate("() => AutoformMath.refresh(document.querySelector('.bp-dag-integrated'))") is True
    assert page.evaluate("() => document.activeElement===__titleMathControls[0] && __titleMathControls.every(node=>node.isConnected)")
    assert outline.evaluate("node=>node===__titleMathControls[0]")
    assert related.evaluate("node=>node===__titleMathControls[1]")
    assert ancestor.evaluate("node=>node===__titleMathControls[2]")
    for control, tex in ((outline, r"\ZZ/n"), (around, r"\ZZ/n"), (related, r"\mathbb{Z}/n"), (ancestor, r"\ZZ/n")):
        playwright.expect(control.locator(".arithmatex")).to_have_count(1)
        playwright.expect(control.locator(".arithmatex")).to_have_attribute("data-autoform-math-source", r"\(" + tex + r"\)")
        playwright.expect(control.locator("mjx-container")).to_have_count(1)
        # The pinned engine must expand the project macro to the actual
        # double-struck Z glyph, not merely emit any nonempty formula shell.
        playwright.expect(control.locator("mjx-c.mjx-c2124")).to_have_count(1)
        assert control.locator("mjx-c").evaluate_all(
            "glyphs=>glyphs.length>=3 && glyphs.every(glyph=>"
            "!['none','normal',''].includes(getComputedStyle(glyph,'::before').content))"
        )
        playwright.expect(control.locator("code")).to_have_text("$literal$")
        assert control.locator("code .arithmatex, code mjx-container, [tabindex], [role=application]").count() == 0
        assert control.locator("mjx-merror, merror, script, iframe, img").count() == 0
        assert control.evaluate("node=>!node.classList.contains('arithmatex')")
    _assert_hit(page, outline)
    outline.locator("mjx-container").click(button="right")
    playwright.expect(page.get_by_role("menu")).to_have_count(0)
    page.keyboard.press("Escape")
    related.focus()
    assert page.evaluate("() => AutoformMath.refresh(document.querySelector('.bp-reading-wiki-links'))") is True
    playwright.expect(related).to_be_focused()
    playwright.expect(related).to_have_attribute("href", foundation_route)
    assert related.evaluate("node=>node===__titleMathControls[1]")
    _assert_hit(page, related)
    page.keyboard.press("Enter")
    page.wait_for_url(foundation_route)
    _reading_card(page, "algebra/title-foundation")
    assert page.evaluate("() => __titleMathClicks===1 && document===__titleMathDocument")
    # The actual authored math-bearing leaf is now the nonlinked current
    # breadcrumb, and its authored module remains a canonical ancestor link.
    playwright.expect(page.locator(".bp-reading-wiki-links h5")).to_have_text(["Linked from"])
    ancestor = page.locator(".bp-dag-breadcrumb a").filter(has=page.locator(".arithmatex"))
    current = page.locator('.bp-dag-breadcrumb li[aria-current="page"]')
    ancestor.evaluate("node=>window.__titleMathAncestor=node")
    current.evaluate("node=>window.__titleMathCurrentCrumb=node")
    _paint_frame(page)
    # The breadcrumb's math refresh must not move the stage the map draws in.
    stage_before = page.locator(".bp-dag-stage").bounding_box()
    assert stage_before is not None
    # The map sets its own formula titles, and the breadcrumb's refresh must not set them again. A title keeps its
    # node while it is off screen, so each formula is checked in its title, not in the map.
    playwright.expect(page.locator(".bp-whole-map .pm-tex mjx-container").first).to_be_attached()
    page.evaluate("() => { window.__titleMathMapGlyphs = Array.from(document.querySelectorAll('.bp-whole-map .pm-tex mjx-container')); }")
    ancestor.focus()
    assert page.evaluate("() => AutoformMath.refresh(document.querySelector('.bp-dag-breadcrumb'))") is True
    playwright.expect(ancestor).to_be_focused()
    playwright.expect(ancestor).to_have_attribute("href", scope_route)
    assert ancestor.evaluate("node=>node===__titleMathAncestor")
    assert current.evaluate("node=>node===__titleMathCurrentCrumb && !node.hasAttribute('tabindex')")
    playwright.expect(current.locator("a, button, summary")).to_have_count(0)
    for crumb, tex in ((ancestor, r"\ZZ/n"), (current, r"\mathbb{Z}/n")):
        playwright.expect(crumb.locator(".arithmatex")).to_have_attribute("data-autoform-math-source", r"\(" + tex + r"\)")
        playwright.expect(crumb.locator("mjx-container")).to_have_count(1)
        playwright.expect(crumb.locator("mjx-c.mjx-c2124")).to_have_count(1)
        playwright.expect(crumb.locator("code")).to_have_text("$literal$")
        assert crumb.locator("code .arithmatex, code mjx-container, [tabindex], [role=application]").count() == 0
        assert crumb.locator("mjx-merror, merror, script, iframe, img").count() == 0
        assert crumb.evaluate("node=>!node.classList.contains('arithmatex')")
    assert page.locator(".bp-dag-stage").bounding_box() == stage_before
    assert page.evaluate("() => __titleMathMapGlyphs.every(glyph => glyph.closest('.pm-tex') !== null)")
    ancestor.locator("mjx-container").click(button="right")
    playwright.expect(page.get_by_role("menu")).to_have_count(0)
    page.keyboard.press("Escape")
    # BrowserContext uses the same genuine pinned router for a native
    # Control-click popup; no navigation callback or payload is substituted.
    # WebKit reports modified native tabs at context level without a Page popup.
    _routes(page.context, site_url, marked_math_runtime, graph_client=True)
    with page.context.expect_page() as opened:
        ancestor.click(modifiers=["Control"])
    popup = opened.value
    try:
        popup.wait_for_url(scope_route)
        assert page.url == foundation_route
        assert page.evaluate("() => document===__titleMathDocument")
    finally:
        popup.close()
    ancestor.focus()
    _assert_hit(page, ancestor)
    page.keyboard.press("Enter")
    page.wait_for_url(scope_route)
    page.go_back()
    page.wait_for_url(foundation_route)
    playwright.expect(current.locator("mjx-container")).to_have_count(1)
    playwright.expect(page.locator(".bp-reading-body > .bp-reading-source")).to_have_count(1)
    assert page.evaluate("() => document===__titleMathDocument")
    page.go_back()
    page.wait_for_url(first)
    # Back commits the route and then restores the view saved with it, which draws the outline again. Focus the outline
    # once the navigation is done, or that redraw takes the focused link away.
    playwright.expect(page.locator(".bp-dag-integrated")).not_to_have_attribute("aria-busy", "true")
    playwright.expect(related).to_have_attribute("href", foundation_route)
    outline.focus()
    outline.evaluate("node=>window.__titleMathReturnOutline=node")
    assert page.evaluate("() => AutoformMath.refresh(document.querySelector('.bp-dag-navigation-inner'))") is True
    assert outline.evaluate("node=>node===__titleMathReturnOutline && document.activeElement===node")
    page.keyboard.press("Enter")
    page.wait_for_url(scope_route)
    assert page.evaluate("() => document===__titleMathDocument")
    assert documents == [urlsplit(first)._replace(fragment="").geturl()]


def test_explorer_title_math_has_no_raw_tex_tooltips_or_clipped_focus_rings(
    desktop_page: object, marked_math_site_url: str, marked_math_runtime: object
) -> None:
    """A tooltip shows a title's TeX as typed, and the site's clip on a list holding a formula cut its links' rings."""
    from tests.ui.test_integrated_explorer_browser import _routes

    page, site_url = desktop_page, marked_math_site_url
    _routes(page, site_url, marked_math_runtime, graph_client=True)
    foundation_route = _site_route(page, site_url, "algebra/title-foundation")
    page.goto(_site_route(page, site_url, "algebra/title-target"))
    _ready_site(page)
    related = page.locator('.bp-reading-wiki-list a[href="' + foundation_route + '"]')
    playwright.expect(related.locator("mjx-container")).to_have_count(1)
    outline = page.locator('.bp-dag-navigation-link[data-navigation-node-id="algebra"]')
    ancestor = page.locator(".bp-dag-breadcrumb a").filter(has=page.locator(".arithmatex"))
    for control in (outline, ancestor):
        assert control.get_attribute("title") is None
    assert ancestor.evaluate("node => node.parentElement.hasAttribute('title')") is False
    # A title without a formula keeps its tooltip.
    plain = page.locator(".bp-dag-navigation-link:not(:has(.arithmatex))").first
    assert plain.evaluate("node => node.title !== '' && node.title === node.textContent")
    # The link's ring is drawn 2px outside it, at the list's edge.
    assert related.evaluate("node => getComputedStyle(node.closest('ul')).overflowX") == "visible"


# Each map title with a formula: its height as drawn, its clamp and its line height; its height laid out with nothing
# cutting it, and the bottom of each of its lines there (its text's and its formulas' boxes, grouped by line); and how
# far the foot of an italic n in it sits above its line's baseline, which an empty inline block just after the n's
# formula marks.
_TITLE_LINES = """nodes => nodes.map(node => {
  const style = node.getAttribute('style'), most = Number(node.style.getPropertyValue('-webkit-line-clamp'));
  const height = node.getBoundingClientRect().height, step = parseFloat(node.style.lineHeight);
  node.style.setProperty('display', 'block'); node.style.setProperty('-webkit-line-clamp', 'none');
  node.style.setProperty('max-height', 'none');
  const box = node.getBoundingClientRect(), rects = [], lines = [];
  node.querySelectorAll('mjx-container > mjx-math').forEach(math => rects.push(math.getBoundingClientRect()));
  const texts = document.createTreeWalker(node, NodeFilter.SHOW_TEXT);
  while (texts.nextNode()) {
    if (texts.currentNode.parentElement.closest('mjx-container')) continue;
    const range = document.createRange();
    range.selectNodeContents(texts.currentNode);
    rects.push(...range.getClientRects());
  }
  rects.filter(rect => rect.height > 0).map(rect => [rect.top - box.top, rect.bottom - box.top])
    .sort((a, b) => a[0] - b[0]).forEach(([top, bottom]) => {
      const last = lines[lines.length - 1];
      if (last && top < last[1] - 2) last[1] = Math.max(last[1], bottom); else lines.push([top, bottom]);
    });
  node.setAttribute('style', style);
  const glyph = node.querySelector('mjx-c.mjx-c1D45B');
  let foot = null;
  if (glyph) {
    const mark = document.createElement('span');
    mark.style.cssText = 'display: inline-block; width: 0; height: 0';
    glyph.closest('mjx-container').after(mark);
    foot = mark.getBoundingClientRect().top - glyph.getBoundingClientRect().bottom;
    mark.remove();
  }
  return {title: node.textContent, most, step, height, natural: box.height, lines: lines.map(line => line[1]), foot};
})"""


def test_the_maps_titles_with_formulas_show_whole_lines(
    desktop_page: object, marked_math_site_url: str, marked_math_runtime: object
) -> None:
    """WebKit's line clamp counted the lines inside a formula's inline blocks, and cut a part's or a card's title with a
    formula to its top few pixels."""
    from tests.ui.test_integrated_explorer_browser import _routes

    page, site_url = desktop_page, marked_math_site_url
    _routes(page, site_url, marked_math_runtime, graph_client=True)
    page.goto(_site_route(page, site_url, "algebra/title-target"))
    _ready_site(page)
    for kind in ("pm-title", "pm-card-title"):
        playwright.expect(page.locator(f".bp-whole-map .pm-tex.{kind} mjx-container").first).to_be_attached()
    playwright.expect(page.locator(".bp-whole-map .pm-tex-waiting")).to_have_count(0)
    titles = page.locator(".bp-whole-map .pm-tex").evaluate_all(_TITLE_LINES)
    # A title that fits its lines shows whole, and a longer one ends after its last line, however tall a formula makes
    # that line.
    fits = [title for title in titles if len(title["lines"]) <= title["most"]]
    cut = [title for title in titles if len(title["lines"]) > title["most"]]
    assert fits and cut, titles
    # A cut line holds a formula taller than the line height.
    assert any(title["lines"][title["most"] - 1] > title["most"] * title["step"] for title in cut), titles
    assert all(title["height"] >= max(title["natural"], title["lines"][-1]) - 0.5 for title in fits), titles
    assert all(title["lines"][title["most"] - 1] - 0.5 <= title["height"] < title["natural"] - 1 for title in cut), (
        titles
    )
    # A formula sits on its line, as the text beside it does.
    feet = [title["foot"] for title in titles if title["foot"] is not None]
    assert feet and all(abs(foot) <= 1.5 for foot in feet), titles


def test_tab_titles_place_lines_and_accessible_names_read_title_math_as_text(
    desktop_page: object, marked_math_site_url: str, marked_math_runtime: object
) -> None:
    """A tab title, a place line or an accessible name cannot typeset: a formula reads as text and code keeps its dollars."""
    from tests.ui.test_integrated_explorer_browser import _routes

    page, site_url = desktop_page, marked_math_site_url
    _routes(page, site_url, marked_math_runtime, graph_client=True)
    page.goto(_site_route(page, site_url, "algebra"))
    _ready_site(page)
    handle, heading = page.locator(".bp-dag-sheet-handle"), page.locator(".bp-dag-viewer > h1.bp-dag-sr-only")
    # The topic's tab and heading read the page's own title; a project macro such as \ZZ reads as its name.
    playwright.expect(page).to_have_title("Groups ZZ/n and code $literal$")
    playwright.expect(heading).to_have_text("Groups ZZ/n and code $literal$")
    playwright.expect(handle).to_have_attribute("aria-label", "Groups ZZ/n and code $literal$, reading")
    page.locator(".bp-dag-search").fill("algebra/title-foundation")
    hit = page.locator('.bp-dag-result[data-result-id="algebra/title-foundation"]')
    playwright.expect(hit.locator(".bp-dag-result-place")).to_have_text("Groups ZZ/n and code $literal$")
    hit.click()
    playwright.expect(page).to_have_title("Groups ℤ/n and code $literal$")
    playwright.expect(heading).to_have_text("Groups ℤ/n and code $literal$")
    playwright.expect(handle).to_have_attribute("aria-label", "Groups ℤ/n and code $literal$, reading")


def test_failed_reader_reconciliation_opens_current_permalink_in_fresh_native_tab(
    desktop_page: object, marked_math_site_url: str, marked_math_runtime: object
) -> None:
    """One real renderer boundary rejects SPA B; a native noopener tab loads B's complete source."""
    from tests.ui.test_integrated_explorer_browser import _routes
    from tests.ui.test_integrated_selected_focus_browser import _complete_source, _published_source

    page, site_url = desktop_page, marked_math_site_url
    documents: list[str] = []
    page.context.on("request", lambda request: documents.append(request.url)
                    if request.resource_type == "document" else None)
    _routes(page.context, site_url, marked_math_runtime, graph_client=True)
    first = _site_route(page, site_url, "algebra/result")
    failed = _site_route(page, site_url, "topology/result")
    page.goto(first)
    _ready_site(page)
    assert page.evaluate("() => AutoformMath.refresh(document.querySelector('.bp-reading-body'))") is True
    playwright.expect(_reading_card(page, "algebra/result").locator("mjx-container")).to_have_count(5)
    page.evaluate("""() => {
      window.__failureDocument=document;window.__failureReading=document.querySelector('.bp-reading-body > .bp-reading-source');
      window.__readingBoundaryFailure=0;
      const actual=Element.prototype.replaceChildren;
      Element.prototype.replaceChildren=function(...nodes){
        if(this.classList.contains('bp-reading-body')&&!__readingBoundaryFailure){
          __readingBoundaryFailure++;Element.prototype.replaceChildren=actual;
          throw new Error('Injected one-shot reading reconciliation failure');
        }
        return actual.apply(this,nodes);
      };
    }""")
    page.locator(".bp-dag-search").fill("topology/result")
    target = page.locator('.bp-dag-result[data-result-id="topology/result"]')
    playwright.expect(target).to_be_visible()
    _assert_hit(page, target)
    target.click()
    page.wait_for_url(failed)
    fallback = page.get_by_role("link", name="Open complete article in a new tab", exact=True)
    playwright.expect(fallback).to_be_visible()
    playwright.expect(fallback).to_have_attribute("href", failed)
    playwright.expect(fallback).to_have_attribute("target", "_blank")
    assert "noopener" in (fallback.get_attribute("rel") or "").split()
    assert page.evaluate("() => __readingBoundaryFailure===1 && document===__failureDocument && "
                         "document.querySelector('.bp-reading-body > .bp-reading-source')===__failureReading")
    assert documents == [urlsplit(first)._replace(fragment="").geturl()]
    _assert_hit(page, fallback)
    with page.context.expect_page() as opened:
        fallback.click()
    recovered = opened.value
    try:
        recovered.wait_for_url(failed)
        _ready_site(recovered)
        assert recovered.evaluate("() => window.opener===null && !window.__failureDocument && !window.__readingBoundaryFailure")
        assert recovered.evaluate("() => AutoformMath.refresh(document.querySelector('.bp-reading-body'))") is True
        card = _reading_card(recovered, "topology/result")
        playwright.expect(card.locator(".arithmatex:not(.bp-dependencies .arithmatex)")).to_have_count(5)
        playwright.expect(card.locator("mjx-container:not(.bp-dependencies mjx-container)")).to_have_count(5)
        # All eight authored math-bearing reference titles are additional
        # controls, not substitutes for any of the five statement formulas.
        titles = card.locator(".bp-dependencies .arithmatex")
        playwright.expect(titles).to_have_count(8)
        assert titles.evaluate_all("nodes=>nodes.map(node=>node.getAttribute('data-autoform-math-source'))") == [r"\(\ZZ/n\)"] * 8
        playwright.expect(titles.locator("mjx-container")).to_have_count(8)
        playwright.expect(titles.locator("mjx-c.mjx-c2124")).to_have_count(8)
        assert titles.locator("mjx-c").evaluate_all("""nodes=>nodes.length>=24&&nodes.every(node=>
          !['none','normal',''].includes(getComputedStyle(node,'::before').content))""")
        playwright.expect(card.locator(".bp-dependencies code")).to_have_text(["$literal$"] * 8)
        assert card.locator(".bp-dependencies [tabindex], .bp-dependencies [role=application]").count() == 0
        playwright.expect(card.locator(".arithmatex")).to_have_count(13)
        playwright.expect(card.locator("mjx-container")).to_have_count(13)
        playwright.expect(card.locator("mjx-merror, merror")).to_have_count(0)
        playwright.expect(card).to_contain_text("Final sentence of the complete statement.")
        _complete_source(recovered, _published_source(recovered, failed))
        assert recovered.evaluate("() => MathJax.version==='3.2.2'")
        assert page.url == failed
        assert page.evaluate("() => document===__failureDocument && "
                             "document.querySelector('.bp-reading-body > .bp-reading-source')===__failureReading")
        assert documents == [urlsplit(first)._replace(fragment="").geturl(), urlsplit(failed)._replace(fragment="").geturl()]
    finally:
        recovered.close()


@pytest.mark.parametrize("explorer", [False, True])
def test_marked_reader_link_math_does_not_steal_native_navigation_keys(
    desktop_page: object, marked_math_site_url: str, marked_math_runtime: object, explorer: bool
) -> None:
    """Published Markdown creates the control; the pinned menu's saved accessibility setting is genuine."""
    from tests.ui.test_integrated_explorer_browser import _math_source, _routes

    page, site_url = desktop_page, marked_math_site_url
    if explorer:
        page.add_init_script("localStorage.setItem('MathJax-Menu-Settings', JSON.stringify({explorer: true}))")
    documents: list[str] = []
    page.on("request", lambda request: documents.append(request.url) if request.resource_type == "document" else None)
    _routes(page, site_url, marked_math_runtime, graph_client=True)
    first = _site_route(page, site_url, "algebra/base")
    page.goto(first)
    _ready_site(page)
    page.evaluate("() => window.__controlMathDocument = document")
    assert page.evaluate("() => AutoformMath.refresh(document.querySelector('.bp-reading-body'))") is True
    card = _reading_card(page, "algebra/base")
    playwright.expect(card.locator("mjx-container")).to_have_count(2)
    outside = card.locator("mjx-container").first
    assert _math_source(page, outside) == "0"
    if explorer:
        playwright.expect(outside).to_have_attribute("role", "application")
    else:
        playwright.expect(outside).to_have_attribute("tabindex", "0")
    link = card.locator("a:has(mjx-container)")
    playwright.expect(link).to_have_count(1)
    control_math = link.locator("mjx-container")
    playwright.expect(control_math).to_have_count(1)
    playwright.expect(link.locator(".arithmatex")).to_have_attribute("data-autoform-math-source", r"\(y^2\)")
    playwright.expect(control_math.locator("mjx-msup")).to_have_count(1)
    assert control_math.locator("mjx-c").evaluate_all(
        "glyphs => glyphs.length >= 2 && glyphs.every(glyph => "
        "!['none', 'normal', ''].includes(getComputedStyle(glyph, '::before').content))"
    )
    assert link.locator("[tabindex], [role=application]").count() == 0
    playwright.expect(card.locator("mjx-merror, merror")).to_have_count(0)
    _assert_hit(page, link)
    # This formula deliberately has no source-menu control; the ordinary
    # formula above still passed genuine menu readback through _math_source.
    control_math.click(button="right")
    playwright.expect(page.get_by_role("menu")).to_have_count(0)
    page.keyboard.press("Escape")
    link.focus()
    page.keyboard.press("Enter")
    page.wait_for_url(_site_route(page, site_url, "algebra/result"))
    playwright.expect(_reading_card(page, "algebra/result").locator("mjx-container")).to_have_count(5)
    assert page.evaluate("() => document === __controlMathDocument")
    assert documents == [urlsplit(first)._replace(fragment="").geturl()]


def _paint_frame(page: object) -> None:
    page.evaluate("() => new Promise(done => requestAnimationFrame(() => requestAnimationFrame(done)))")



def _assert_sheet_state(page: object, *, selected: str | None, opened: bool) -> None:
    _paint_frame(page)
    state = page.locator(".bp-dag-viewer").evaluate(
        "host => ({selected: host.classList.contains('bp-dag-has-selection'), "
        "opened: host.classList.contains('bp-dag-sheet-open')})"
    )
    assert state == {"selected": selected is not None, "opened": opened}
    playwright.expect(page.locator(".bp-dag-sheet-handle")).to_have_attribute("aria-expanded", str(opened).lower())
    inner = page.locator(".bp-dag-inspector-inner")
    assert inner.get_attribute("inert") == (None if opened else "")
    assert inner.get_attribute("aria-hidden") == (None if opened else "true")
    # The map follows the book's selection mark, so it lets go of its card when the book does.
    card = page.locator(".bp-whole-map .pm-result.pm-selected")
    if selected is not None:
        playwright.expect(card).to_have_attribute("data-result", selected)
    else:
        playwright.expect(card).to_have_count(0)



def test_widening_with_the_book_focused_keeps_its_focus_and_the_map_fills_the_wider_stage(
    desktop_page: object, site_url: str
) -> None:
    page = desktop_page
    page.emulate_media(reduced_motion="reduce")
    page.set_viewport_size({"width": 1000, "height": 800})
    _open_site(page, site_url, "dependencies/chapters/algebra.html#node=algebra%2Fresult")
    # Once the map has its style and draws.
    playwright.expect(page.locator(".bp-whole-map .pm-part").first).to_be_visible()
    _paint_frame(page)
    book = page.locator(".bp-dag-breadcrumb .bp-dag-book")
    playwright.expect(book).to_have_text("Home")
    playwright.expect(book).to_have_attribute("href", site_url + "/index.html")
    book.focus()
    map_view = page.locator(".bp-whole-map .pm-stage > svg")
    before = map_view.bounding_box()
    assert before is not None
    page.set_viewport_size({"width": 1280, "height": 900})
    playwright.expect(page.locator(".bp-dag-book")).to_have_count(1)
    _paint_frame(page)
    playwright.expect(book).to_have_attribute("href", site_url + "/index.html")
    playwright.expect(book).to_be_focused()
    # Width changes may refold the trail, restoring its matching native link.
    # Painting again at that width must not replace it a second time.
    book.evaluate("node => window.__resizedHomeCrumb = node")
    _paint_frame(page)
    assert book.evaluate("node => node === __resizedHomeCrumb && node === document.activeElement")
    # The whole map follows its stage to the new size.
    after, stage = map_view.bounding_box(), page.locator(".bp-dag-stage").bounding_box()
    assert after is not None and stage is not None
    assert after["width"] != before["width"] and after["height"] != before["height"]
    assert abs(after["width"] - stage["width"]) < 1 and abs(after["height"] - stage["height"]) < 1



def test_a_deep_long_rail_trail_keeps_its_full_accessible_names(
    desktop_page: object, site_url: str
) -> None:
    """Logical ancestors come from authored catalog titles; elision must retain their full accessible names."""
    page = desktop_page
    labels = (
        "Collected mathematical foundations and supporting results",
        "Topological vector spaces and infinite-dimensional functional analysis",
        "The complete mathematical statement and prerequisite structure of the current result",
    )
    canonical = _site_route(page, site_url, "algebra")
    def long_titles(route: object) -> None:
        index = route.fetch().json()
        titles = dict(zip(("roadmap", "algebra", "algebra/result"), labels))
        for node in index["nodes"]:
            if node["id"] in titles:
                node["title"] = titles[node["id"]]
        route.fulfill(json=index)
    def long_authored_heading(route: object) -> None:
        body = route.fetch().text()
        body, replaced = re.subn(r'(<h1\b[^>]*>)Algebra(?=<)', lambda match: match[1] + labels[1], body, count=1)
        assert replaced == 1
        body = body.replace('data-page-title="Algebra"', 'data-page-title="' + labels[1] + '"')
        route.fulfill(content_type="text/html", body=body)
    page.route("**/dependencies/index.json", long_titles)
    page.route("**" + urlsplit(canonical).path, long_authored_heading)
    _open_site(page, site_url, "dependencies/chapters/algebra.html#node=algebra%2Fresult")
    crumbs = page.locator(".bp-dag-breadcrumb li")
    playwright.expect(crumbs).to_have_count(4)
    for index, label in enumerate(("Home", *labels)):
        item = crumbs.nth(index)
        playwright.expect(item).to_have_text(label)
        assert item.evaluate(
            "item => item.scrollWidth <= item.clientWidth + 1 || item.title === item.textContent || item.querySelector('a')?.title === item.textContent"
        ), "An elided mathematical ancestor has no full tooltip"
    link = page.locator('.bp-dag-navigation-link[data-navigation-node-id="algebra"]')
    playwright.expect(link).to_have_text(labels[1])
    playwright.expect(link).to_have_attribute("title", labels[1])
    rail_box, box = page.locator(".bp-dag-navigation").bounding_box(), link.bounding_box()
    assert rail_box is not None and box is not None
    assert box["x"] >= rail_box["x"] and box["x"] + box["width"] <= rail_box["x"] + rail_box["width"] + 1
    heading = page.locator(".bp-reading-body h1")
    playwright.expect(heading).to_have_text(labels[1])
    assert heading.evaluate("node => node.scrollWidth <= node.clientWidth + 1")



@pytest.mark.parametrize("width", (390, 1000, 1280))
def test_sheet_selection_close_clear_filter_and_history_states_stay_consistent(
    desktop_page: object, explorer_consumer: _ExplorerConsumer, width: int,
) -> None:
    """Keep atomic close/clear/filter behavior after genuine route commits."""
    page = desktop_page
    page.emulate_media(reduced_motion="reduce")
    page.set_viewport_size({"width": width, "height": 900})
    _open_consumer(page, explorer_consumer, "chapter/middle")
    page.evaluate("window.__consumerDocument=document")
    _consumer_selected(page, explorer_consumer, "chapter/middle")
    _assert_sheet_state(page, selected="chapter/middle", opened=True)
    handle = page.locator(".bp-dag-sheet-handle")
    if width == 390:
        # Half, then full, then the peek; one more tap opens half again.
        handle.click()
        _assert_sheet_state(page, selected="chapter/middle", opened=True)
        handle.click()
        _assert_sheet_state(page, selected="chapter/middle", opened=False)
        handle.click()
        _assert_sheet_state(page, selected="chapter/middle", opened=True)
    # Route navigation may legitimately change the scene. Clearing the already
    # committed selection must not introduce the reviewed 1000px vertical jump.
    stage = page.locator(".bp-dag-stage")
    original = stage.bounding_box()
    assert original is not None
    # Escape in the reader clears the selection.
    _reading_card(page, "chapter/middle").locator("details.bp-dependencies > summary").press("Escape")
    _assert_sheet_state(page, selected=None, opened=width > 720)
    if width == 1000:
        assert abs(stage.bounding_box()["y"] - original["y"]) < 2, "Clearing selection moved the map vertically"
    assert page.url == explorer_consumer.route("chapter/middle")
    playwright.expect(page.locator(".bp-reading-body h1")).to_have_text(explorer_consumer.heading("chapter/middle"))

    if width == 390:
        handle.click()
    # Ordinary reading links in each statement's own dependency disclosure,
    # rather than forced offscreen node clicks, retain each entry's open
    # reader state for the Back/Forward assertions.
    _open_dependency(_reading_card(page, "chapter/middle"), explorer_consumer, "chapter/foundation").click()
    _consumer_selected(page, explorer_consumer, "chapter/foundation")
    _open_dependency(_reading_card(page, "chapter/foundation"), explorer_consumer, "chapter/middle").click()
    _consumer_selected(page, explorer_consumer, "chapter/middle")
    _assert_sheet_state(page, selected="chapter/middle", opened=True)
    before_filter = stage.bounding_box()
    assert before_filter is not None
    page.locator(".bp-dag-filter-summary").click()
    checkbox = page.locator('.bp-dag-filter-popover input[value="can_prove"]')
    if width == 1000:
        popup = page.locator(".bp-dag-filter-popover")
        metrics = popup.evaluate("""popup => {
          const rect=element=>element.getBoundingClientRect().toJSON();
          const checkbox=popup.querySelector('input[value="can_prove"]');
          const style=getComputedStyle(popup), box=rect(checkbox);
          return {viewport:{width:innerWidth,height:innerHeight},popup:rect(popup),checkbox:box,
            anchor:rect(popup.closest('.bp-dag-filters')),position:style.position,left:style.left,right:style.right,
            hit:document.elementFromPoint(box.x+box.width/2,box.y+box.height/2)===checkbox};
        }""")
        print("AUTOFORM_STATUS_POPUP_GEOMETRY " + json.dumps(metrics, sort_keys=True))
        screenshots = os.environ.get("AUTOFORM_UI_SCREENSHOT_DIR")
        if screenshots:
            directory = Path(screenshots)
            directory.mkdir(parents=True, exist_ok=True)
            page.screenshot(path=str(directory / "status-popup-1000.png"))
            (directory / "status-popup-1000.json").write_text(json.dumps(metrics, indent=2) + "\n", encoding="utf-8")
        bounds, viewport = metrics["popup"], metrics["viewport"]
        assert 0 <= bounds["x"] and bounds["x"] + bounds["width"] <= viewport["width"], metrics
        assert 0 <= bounds["y"] and bounds["y"] + bounds["height"] <= viewport["height"], metrics
        assert metrics["hit"] is True, metrics
        _assert_hit(page, checkbox)
    checkbox.uncheck()
    # Filtering out the selection's status keeps the selection and the reader as they were.
    _assert_sheet_state(page, selected="chapter/middle", opened=True)
    if width == 1000:
        after_filter = stage.bounding_box()
        assert after_filter is not None and abs(after_filter["y"] - before_filter["y"]) < 2, "Filtering moved the map vertically"
    # The map is told which statuses to show, and dims the rest, the selected card included.
    playwright.expect(page.locator(".bp-dag-viewer")).to_have_attribute("data-map-statuses", re.compile(r"^(?!.*\bcan_prove\b)"))
    playwright.expect(page.locator(".bp-whole-map .pm-result.pm-selected")).to_have_class(re.compile(r"\bpm-dimmed\b"))
    page.go_back()
    _consumer_selected(page, explorer_consumer, "chapter/foundation")
    _assert_sheet_state(page, selected="chapter/foundation", opened=True)
    page.go_forward()
    _consumer_selected(page, explorer_consumer, "chapter/middle")
    _assert_sheet_state(page, selected="chapter/middle", opened=True)
    playwright.expect(page.locator('.bp-dag-filter-popover input[value="can_prove"]')).not_to_be_checked()
    assert page.evaluate("document===window.__consumerDocument") is True


def test_complete_reader_has_native_actions_without_the_legacy_summary_chrome(
    desktop_page: object, explorer_consumer: _ExplorerConsumer,
) -> None:
    """The old Close-details/status/Open-article row is replaced by full native reading."""
    page = desktop_page
    page.set_viewport_size({"width": 1440, "height": 900})
    _open_consumer(page, explorer_consumer, "chapter/middle")
    page.evaluate("window.__consumerDocument=document")
    reader = page.locator(".bp-reading-body")
    playwright.expect(reader.locator("h1")).to_have_text(explorer_consumer.heading("chapter/middle"))
    card = _reading_card(page, "chapter/middle")
    playwright.expect(card.locator(".arithmatex")).to_have_count(1)
    stage, pane = page.locator(".bp-dag-stage").bounding_box(), page.locator(".bp-reading-pane").bounding_box()
    assert stage is not None and pane is not None and stage["x"] + stage["width"] <= pane["x"] + 1
    prerequisite = _open_dependency(card, explorer_consumer, "chapter/foundation")
    assert urljoin(page.url, prerequisite.get_attribute("href")) == explorer_consumer.route("chapter/foundation")
    prerequisite.scroll_into_view_if_needed()
    _assert_hit(page, prerequisite)
    prerequisite.click()
    _consumer_selected(page, explorer_consumer, "chapter/foundation")
    page.go_back()
    _consumer_selected(page, explorer_consumer, "chapter/middle")
    assert page.evaluate("document===window.__consumerDocument") is True


def test_details_read_as_mathematics_not_as_instructions(desktop_page: object, explorer_consumer: _ExplorerConsumer) -> None:
    page = desktop_page
    _open_consumer(page, explorer_consumer, "chapter/target")
    reader = page.locator(".bp-reading-body")
    playwright.expect(reader.locator("h1")).to_have_text(explorer_consumer.heading("chapter/target"))
    card = _reading_card(page, "chapter/target")
    playwright.expect(card).to_contain_text("Final sentence of the complete target statement.")
    assert len(card.inner_text()) > 420
    assert len(explorer_consumer.records["chapter/target"]["summary"]) <= 420
    playwright.expect(card.locator(".arithmatex")).to_have_count(1)
    assert card.locator(".arithmatex").inner_text() == r"\(0=0\)"
    # Dependency links still come from the real index, and the complete
    # mathematical statement remains the primary document rather than a preview.
    # They show once, in the selected statement's own disclosure, which opens with it.
    playwright.expect(card.locator("details.bp-dependencies")).to_have_attribute("open", "")
    playwright.expect(_open_dependency(card, explorer_consumer, "chapter/middle")).to_be_visible()
    # Old permalinks that name the removed inspector's path direction still select their statement; the direction no
    # longer chooses what the map draws.
    for direction in ("prerequisites", "dependents", "both"):
        page.goto(explorer_consumer.url + "/dependencies/chapters/chapter.html#node=chapter%2Fmiddle&direction=" + direction)
        _consumer_selected(page, explorer_consumer, "chapter/middle")
        playwright.expect(_reading_card(page, "chapter/target")).to_contain_text("Final sentence of the complete target statement.")


@pytest.mark.parametrize(("name", "counts"), (("mixed", "4 statements"), ("flat", "100 of 1,000")))
def test_the_rail_counts_in_words_that_agree_with_their_numbers(
    desktop_page: object, explorer_consumer: _ExplorerConsumer, name: str, counts: str,
) -> None:
    """Count wording now belongs to the canonical Results view, not a duplicate rail overview."""
    page = desktop_page
    _open_consumer(page, explorer_consumer, name)
    _browse_contents(page, "Statements in this section")
    playwright.expect(page.locator(".bp-dag-inventory-summary")).to_have_text(counts)
    graph = explorer_consumer.graphs[name]
    assert len(graph["nodes"]) == (4 if name == "mixed" else 1_000)
    members = {node["id"] for node in graph["nodes"]}
    assert sum(set(relation[:2]) <= members for relation in explorer_consumer.relations) == (1 if name == "mixed" else 0)
    if name == "mixed":
        page.locator(".bp-dag-search").fill("mixed/a")
        playwright.expect(page.locator(".bp-dag-inventory-summary")).to_have_text("1 statement · search the whole roadmap")
    else:
        page.locator(".bp-dag-inventory > .bp-dag-load-more").click()
        playwright.expect(page.locator(".bp-dag-inventory-summary")).to_have_text("200 of 1,000")


def test_semantic_outline_and_status_controls_do_not_repeat_leaf_summary_rows(
    desktop_page: object, explorer_consumer: _ExplorerConsumer,
) -> None:
    """The current leaf has a canonical outline link; other leaves are not duplicated summary rows."""
    page = desktop_page
    _open_consumer(page, explorer_consumer, "chapter/middle")
    navigation = page.locator(".bp-dag-navigation")
    scope = navigation.locator('[data-navigation-node-id="chapter"]')
    playwright.expect(scope).to_have_text("Dependency chapter")
    playwright.expect(scope).to_have_attribute("href", explorer_consumer.route("chapter"))
    playwright.expect(scope).to_have_attribute("title", "Dependency chapter")
    current = navigation.locator('[data-navigation-node-id="chapter/middle"]')
    playwright.expect(current).to_have_count(1)
    playwright.expect(current).to_have_attribute("href", explorer_consumer.route("chapter/middle"))
    playwright.expect(current).to_have_attribute("aria-current", "page")
    playwright.expect(navigation.locator('[data-navigation-node-id="chapter/foundation"], [data-navigation-node-id="chapter/target"]')).to_have_count(0)
    # The map's card names the statement and its status.
    playwright.expect(_map_card(page, "chapter/middle")).to_have_attribute("aria-label", "Middle lemma, ready to prove")
    page.locator(".bp-dag-filter-summary").click()
    filters = page.locator(".bp-dag-filter-popover")
    statuses = {node["status"] for node in explorer_consumer.records.values()}
    playwright.expect(filters.locator(".bp-dag-swatch")).to_have_count(len(statuses))
    for status in statuses:
        expected = sum(node["status"] == status for node in explorer_consumer.records.values())
        row = filters.locator("label").filter(has=page.locator(f'input[value="{status}"]'))
        playwright.expect(row.locator(".bp-dag-check-count")).to_have_text(str(expected))
        # The filter doubles as the legend, so each status says what it means.
        meaning = explorer_consumer.graphs["chapter"]["palette"][status]["meaning"]
        playwright.expect(row.locator(".bp-dag-check-meaning")).to_have_text(meaning)


@pytest.mark.parametrize("width", (721, 800, 1000))
def test_a_filter_never_adds_a_tablet_toolbar_row(desktop_page: object, explorer_consumer: _ExplorerConsumer, width: int) -> None:
    """A filter's longer summary never wraps onto a row of its own and pushes the map down."""
    page = desktop_page
    page.set_viewport_size({"width": width, "height": 900})
    _open_consumer(page, explorer_consumer)
    toolbar, stage = page.locator(".bp-dag-toolbar"), page.locator(".bp-dag-stage")
    before = toolbar.bounding_box(), stage.bounding_box()
    page.locator(".bp-dag-filter-summary").click()
    page.locator('.bp-dag-filter-popover input[value="can_prove"]').uncheck()
    playwright.expect(page.locator(".bp-dag-filter-summary")).to_have_text(re.compile(r"^Filter: \d+ of \d+ statuses$"))
    assert (toolbar.bounding_box()["height"], stage.bounding_box()["y"]) == (before[0]["height"], before[1]["y"])
    # A list adds Back to map beside Browse on the second row, and the toolbar keeps its two rows.
    _browse_contents(page, "Statements in this section")
    back = page.get_by_role("button", name="Back to map", exact=True)
    playwright.expect(back).to_be_visible()
    assert toolbar.bounding_box()["height"] == before[0]["height"]
    row = [box["y"] + box["height"] / 2 for box in (
        page.locator(".bp-dag-filter-summary").bounding_box(), page.locator(".bp-dag-browse").bounding_box(), back.bounding_box())]
    assert max(row) - min(row) < 2, row



def test_a_phone_toolbar_keeps_its_controls_on_one_row_under_search(desktop_page: object, explorer_consumer: _ExplorerConsumer) -> None:
    """At 390px "Filter: all statuses" pushed zoom onto a third row, and the map lost that row's height."""
    page = desktop_page
    page.set_viewport_size({"width": 390, "height": 844})
    _open_consumer(page, explorer_consumer)
    # A child hidden only by visibility still takes its place in the row, so it counts.
    rows = """() => new Set([...document.querySelector('.bp-dag-toolbar').children]
      .filter(child => child.getClientRects().length).map(child => Math.round(child.getBoundingClientRect().top))).size"""
    assert page.evaluate(rows) == 2
    playwright.expect(page.locator(".bp-dag-filter-summary")).to_have_text("Filter: all statuses")
    # A list adds Back to map and has no map to zoom, and its controls still fit one row.
    _browse_contents(page, "Statements in this section")
    playwright.expect(page.get_by_role("button", name="Back to map", exact=True)).to_be_visible()
    assert page.evaluate(rows) == 2



@pytest.mark.parametrize("width", (800, 1000))
def test_a_head_without_a_textbook_link_has_no_blank_row(desktop_page: object, site_url: str, width: int) -> None:
    """The reusable Home/context row is real navigation, never a reserved blank textbook-link row."""
    page = desktop_page
    page.set_viewport_size({"width": width, "height": 900})
    page.emulate_media(reduced_motion="reduce")
    for path in ("dependencies.html", "dependencies/full.html"):
        _open_site(page, site_url, path)
        _assert_hit(page, page.locator(".bp-dag-book"))
        context, toolbar, head = (
            page.locator(selector).bounding_box() for selector in (".bp-dag-context", ".bp-dag-toolbar", ".bp-dag-head")
        )
        assert context is not None and toolbar is not None and head is not None
        assert context["height"] >= 20
        assert 0 <= toolbar["y"] - (context["y"] + context["height"]) <= 12
        assert toolbar["y"] + toolbar["height"] <= head["y"] + head["height"] + 1
        page.locator(".bp-dag-search").fill("algebra/result")
        page.locator('.bp-dag-result[data-result-id="algebra/result"]').click()
        page.wait_for_url(_site_route(page, site_url, "algebra/result"))
        _reading_card(page, "algebra/result")
        after = page.locator(".bp-dag-head").bounding_box()
        assert after is not None and abs(after["height"] - head["height"]) < 2


@pytest.mark.parametrize(
    ("old", "new"),
    (("roadmap/algebra/index.html#result", "wiki/algebra/index.html#result"),
     ("roadmap/index.html#view=list&status=can_prove", "wiki/index.html#view=list&status=can_prove")),
)
def test_an_old_address_loaded_directly_keeps_its_fragment_while_the_book_page_is_slow(
    desktop_page: object, site_url: str, old: str, new: str
) -> None:
    """The stub at a page's old roadmap/ address hands its fragment, an anchor or the old explorer's filters, to the
    page it names, so a slow page still opens where the old link pointed."""
    page = desktop_page
    held: list[object] = []
    _offline(page, site_url)
    page.route(f"{site_url}/{new.partition('#')[0]}", lambda route: held.append(route))
    page.goto(f"{site_url}/{old}", wait_until="commit")
    for _ in range(200):
        if held:
            break
        page.wait_for_timeout(50)
    assert held, "the stub never asked for the book page"
    held.pop().continue_()
    page.wait_for_url(f"{site_url}/{new}")
    # The book mounts the page's reading; a list view keeps the map hidden, so the map is not waited for.
    playwright.expect(page.locator(".bp-reading-body > .bp-reading-source")).to_have_count(1)


@pytest.mark.parametrize("width", (390, 1000, 1440))
def test_the_explorer_head_follows_and_switches_the_readers_colour_scheme(
    desktop_page: object, site_url: str, width: int
) -> None:
    """The site opens in the reader's setting, and the head stands in for Material's hidden sun or moon."""
    page = desktop_page
    page.set_viewport_size({"width": width, "height": 844})
    page.emulate_media(color_scheme="dark", reduced_motion="reduce")
    _open_site(page, site_url, "dependencies/chapters/algebra.html#node=algebra%2Fresult")
    body = page.locator("body")
    playwright.expect(body).to_have_attribute("data-md-color-scheme", "slate")
    flip = page.get_by_role("button", name="Switch light or dark theme", exact=True)
    # It ends the trail row on every width, so it neither adds a row nor joins the wrapping toolbar.
    playwright.expect(page.locator(".bp-dag-context > .bp-dag-theme")).to_have_count(1)
    _assert_hit(page, flip)
    assert flip.get_attribute("title") == "Switch light or dark theme"
    box = flip.bounding_box()
    assert box is not None and (box["width"], box["height"]) == (32, 32)
    flip.click()
    playwright.expect(body).to_have_attribute("data-md-color-scheme", "default")
    # Material keeps the choice over the media query, on this page and the next.
    page.reload()
    _ready_site(page)
    playwright.expect(body).to_have_attribute("data-md-color-scheme", "default")
    page.get_by_role("button", name="Switch light or dark theme", exact=True).click()
    playwright.expect(body).to_have_attribute("data-md-color-scheme", "slate")


def test_dragging_the_reader_without_handle_focus_keeps_the_selected_card_under_the_pointer(
    desktop_page: object, site_url: str,
) -> None:
    """A pointer drag must hold the card even when the press gives no keyboard focus."""
    page = desktop_page
    page.set_viewport_size({"width": 390, "height": 844})
    page.emulate_media(reduced_motion="reduce")
    _open_site(page, site_url, _site_route(page, site_url, "algebra/result").removeprefix(site_url + "/"))
    handle = page.get_by_role("button", name=re.compile(r", reading$"))
    handle.click()
    handle.click()
    playwright.expect(handle).to_have_attribute("aria-expanded", "false")
    # QA's 40833240355/40833244794 probe: suppress only the press's default
    # focus, as on iOS Safari, while the actual pointer handlers still run.
    page.evaluate("""() => {
      document.addEventListener('mousedown', event => event.preventDefault(), true);
      window.__readerDragFocusLog = [];
      document.addEventListener('focusin', event => {
        window.__readerDragFocusLog.push(event.target.className || event.target.tagName);
      }, true);
      if (document.activeElement && document.activeElement.blur) document.activeElement.blur();
    }""")
    playwright.expect(handle).not_to_be_focused()
    node = _map_card(page, "algebra/result")
    _paint_frame(page)
    initial, grip = node.bounding_box(), handle.bounding_box()
    identity = node.element_handle()
    assert initial is not None and grip is not None and identity is not None
    url, history_length = page.url, page.evaluate("history.length")
    reading = page.locator(".bp-reading-body > .bp-reading-source").text_content()
    x, y = grip["x"] + grip["width"] / 2, grip["y"] + grip["height"] / 2
    page.mouse.move(x, y)
    page.mouse.down()
    try:
        page.mouse.move(x, y - 190, steps=8)
        page.mouse.move(x, y - 380, steps=8)
    finally:
        page.mouse.up()
    _paint_frame(page)
    page.wait_for_timeout(300)
    _paint_frame(page)
    opened = node.bounding_box()
    state = page.evaluate("""() => ({
      open: document.querySelector('.bp-dag-viewer').classList.contains('bp-dag-sheet-open'),
      full: document.querySelector('.bp-dag-viewer').classList.contains('bp-dag-sheet-full'),
      handleFocused: document.activeElement === document.querySelector('.bp-dag-sheet-handle'),
      focusLog: window.__readerDragFocusLog
    })""")
    assert state["open"] and not state["full"], state
    assert not state["handleFocused"] and not any("sheet-handle" in str(entry) for entry in state["focusLog"]), state
    playwright.expect(handle).to_have_attribute("aria-expanded", "true")
    playwright.expect(handle).not_to_be_focused()
    assert opened is not None
    assert abs(opened["x"] - initial["x"]) < 2 and abs(opened["y"] - initial["y"]) < 2, (initial, opened, state)
    assert identity.evaluate("node => node === document.querySelector('.bp-whole-map .pm-result[data-result=\"algebra/result\"]')")
    assert page.url == url and page.evaluate("history.length") == history_length
    assert page.locator(".bp-reading-body > .bp-reading-source").text_content() == reading




def test_a_phone_reader_gives_the_article_its_whole_height_and_ends_full_clear_of_the_map_pill(mobile_page: object, site_url: str) -> None:
    """Disclosures pinned under the reader took up to 136px of a 327px reader at half; at full the Map pill covered their last row."""
    page = _open_site(mobile_page, site_url, "dependencies/chapters/algebra.html#node=algebra%2Fresult")
    handle = page.get_by_role("button", name=re.compile(r", reading$"))
    playwright.expect(handle).to_have_attribute("aria-expanded", "true")
    body = page.locator(".bp-reading-body")
    # Nothing is pinned under the article: it runs to the reader's foot.
    assert body.evaluate("node => Math.abs(node.getBoundingClientRect().bottom - node.parentElement.getBoundingClientRect().bottom)") < 1
    box, area = handle.bounding_box(), page.locator(".bp-dag-body").bounding_box()
    assert box is not None and area is not None
    page.mouse.move(box["x"] + box["width"] / 2, box["y"] + box["height"] / 2)
    page.mouse.down()
    page.mouse.move(box["x"] + box["width"] / 2, area["y"] + 20, steps=6)
    page.mouse.up()
    playwright.expect(page.locator(".bp-dag-viewer")).to_have_class(re.compile(r"\bbp-dag-sheet-full\b"))
    # A long article, scrolled to its end, where its links to other articles are.
    body.evaluate("""node => {
      node.querySelector('.bp-reading-source').append(...Array.from({length: 60}, () => document.createElement('p')).map(p => (p.textContent = 'A line.', p)));
      node.scrollTop = node.scrollHeight;
    }""")
    _paint_frame(page)
    assert body.evaluate("node => node.scrollTop > 0")
    last = body.evaluate("node => node.lastElementChild.getBoundingClientRect().bottom")
    pill = page.get_by_role("button", name="Show the map", exact=True).bounding_box()
    assert pill is not None and last <= pill["y"], (last, pill)

def test_a_phone_reader_opens_at_half_snaps_where_it_is_dragged_and_maps_back_from_full(
    mobile_page: object, site_url: str,
) -> None:
    """The phone reader covered the map on arrival, said only "Reading", and ignored a drag on its grabber."""
    page = _open_site(mobile_page, site_url, _site_route(mobile_page, site_url, "algebra/result").removeprefix(site_url + "/"))
    viewer, pane, body = page.locator(".bp-dag-viewer"), page.locator(".bp-reading-pane"), page.locator(".bp-dag-body")
    handle = page.get_by_role("button", name=re.compile(r", reading$"))
    full = re.compile(r"\bbp-dag-sheet-full\b")
    saved = "() => history.state.autoformNavigation.snapshot.readingOpen"
    # Half leaves the top 45% to the map, with the selected card above the sheet.
    playwright.expect(handle).to_have_attribute("aria-expanded", "true")
    playwright.expect(viewer).not_to_have_class(full)
    playwright.expect(handle).to_have_text("Result")
    playwright.expect(handle.locator(".bp-dag-swatch")).to_have_count(1)
    _paint_frame(page)
    sheet, area = pane.bounding_box(), body.bounding_box()
    node = _map_card(page, "algebra/result").bounding_box()
    assert sheet is not None and area is not None and node is not None
    assert sheet["y"] == pytest.approx(area["y"] + area["height"] * .45, abs=2)
    assert area["y"] <= node["y"] and node["y"] + node["height"] <= sheet["y"]
    # The reader's last line can be scrolled into view at half.
    reader = page.locator(".bp-reading-body").bounding_box()
    assert reader is not None and reader["y"] + reader["height"] <= area["y"] + area["height"] + 1
    history_length = page.evaluate("history.length")

    def drag_to(y: float) -> None:
        box = handle.bounding_box()
        assert box is not None
        page.mouse.move(box["x"] + box["width"] / 2, box["y"] + box["height"] / 2)
        page.mouse.down()
        page.mouse.move(box["x"] + box["width"] / 2, y, steps=6)
        page.mouse.up()
        _paint_frame(page)

    drag_to(area["y"] + 20)
    playwright.expect(viewer).to_have_class(full)
    playwright.expect(page.locator(".bp-dag-toolbar")).to_be_hidden()
    assert page.evaluate(saved) is True
    pill = page.get_by_role("button", name="Show the map", exact=True)
    _assert_hit(page, pill)
    pill.click()
    playwright.expect(handle).to_have_attribute("aria-expanded", "false")
    playwright.expect(handle).to_be_focused()
    playwright.expect(pill).to_be_hidden()
    playwright.expect(page.locator(".bp-dag-toolbar")).to_be_visible()
    assert page.evaluate(saved) is False
    peek = pane.bounding_box()
    assert peek is not None and peek["y"] == pytest.approx(area["y"] + area["height"] - 56, abs=2)
    # A drag that stops near the middle snaps to half, and its click is not taken as a tap.
    drag_to(area["y"] + area["height"] * .5)
    playwright.expect(handle).to_have_attribute("aria-expanded", "true")
    playwright.expect(viewer).not_to_have_class(full)
    drag_to(area["y"] + area["height"] - 10)
    playwright.expect(handle).to_have_attribute("aria-expanded", "false")
    assert page.evaluate("history.length") == history_length


_LEAN_FIXTURE = """namespace Fixture

/-- The base object. -/
def base (n : ℕ) : ℕ :=
  match n with
  | 0 => 1
  | k + 1 => 2 * base k

theorem result (n : ℕ) (h : 0 < n) :
    base n ≥ n + 1 := by
  sorry

end Fixture
"""


@pytest.fixture(scope="module")
def lean_site_url(tmp_path_factory: pytest.TempPathFactory) -> Iterator[str]:
    """A published site whose two statements name declarations in a Lean file render read."""
    from mkdocs.commands.build import build
    from mkdocs.config import load_config

    project = tmp_path_factory.mktemp("lean-site") / "project"
    scaffold_project(project, title="Lean fixture")
    (project / "Fixture").mkdir()
    (project / "Fixture/Basic.lean").write_text(_LEAN_FIXTURE, encoding="utf-8")
    roadmap = project / "blueprint/roadmap"
    (roadmap / "README.md").write_text("# Lean fixture\n\n- [Algebra](algebra/README.md)\n", encoding="utf-8")
    folder = roadmap / "algebra"
    folder.mkdir()
    (folder / "README.md").write_text("# Algebra\n\n- [Base](base.md)\n- [Result](result.md)\n", encoding="utf-8")
    write_annotated(
        folder / "base.md",
        "---\ndeclaration: def\nlean: Fixture.base\n---\n\n# Base\n\nThe base object.\n\n## Depends on\n\nNo prerequisites.\n",
    )
    write_annotated(
        folder / "result.md",
        "---\ndeclaration: theorem\nlean: Fixture.result\n---\n\n# Result\n\nThe main result.\n\n## Depends on\n\n- [Base](base.md)\n",
    )
    render_site(project / "blueprint", project / "site-src", lean_root=project)
    build(load_config(config_file=str(project / "mkdocs.yml")))
    with _served(project / "site") as url:
        yield url


def test_a_name_in_a_statements_lean_shows_its_declaration_and_leads_to_its_statement(
    webkit_browser: object, lean_site_url: str,
) -> None:
    """Hovering or focusing a name in a statement's Lean shows its declaration, a definition with its body, and
    following it opens the formalizing statement."""
    with _page(webkit_browser, viewport={"width": 1280, "height": 800}) as page:
        _offline(page, lean_site_url)
        page.goto(f"{lean_site_url}/dependencies/chapters/algebra.html#node=algebra%2Fresult")
        _ready_site(page)
        viewer, card = page.locator(".bp-dag-viewer"), page.locator(".bp-lean-card")
        block = page.locator('.bp-reading-body [data-autoform-node-id="algebra/result"] .bp-lean-source')
        name = block.locator('.bp-lean-ref[data-lean-name="Fixture.base"]')
        # Only the project's name links.
        assert block.locator(".bp-lean-ref").all_inner_texts() == ["base"]
        name.hover()
        playwright.expect(card).to_be_visible()
        playwright.expect(card).to_contain_text("def base (n : ℕ) : ℕ :=")
        playwright.expect(card).to_contain_text("| k + 1 => 2 * base k")
        playwright.expect(card).to_contain_text("Fixture/Basic.lean:4")
        assert name.get_attribute("aria-describedby") == card.get_attribute("id")
        page.keyboard.press("Escape")
        playwright.expect(card).to_be_hidden()
        # The pointer can rest on the card, and leaving both closes it; a hovered name's card closes as the reader scrolls.
        page.mouse.move(2, 2)
        name.hover()
        playwright.expect(card).to_be_visible()
        card.hover()
        page.wait_for_timeout(300)
        playwright.expect(card).to_be_visible()
        page.mouse.move(2, 2)
        playwright.expect(card).to_be_hidden()
        name.hover()
        playwright.expect(card).to_be_visible()
        page.locator(".bp-reading-body").dispatch_event("scroll")
        playwright.expect(card).to_be_hidden()
        page.mouse.move(2, 2)
        # The keyboard reaches the name and shows the same card, which stays as the reader scrolls and while the reader
        # selects in it, and Escape closes it, not the reader.
        name.focus()
        playwright.expect(card).to_be_visible()
        playwright.expect(card).to_contain_text("Fixture.base")
        page.locator(".bp-reading-body").dispatch_event("scroll")
        card.locator("pre").click()
        playwright.expect(card).to_be_visible()
        page.keyboard.press("Escape")
        playwright.expect(card).to_be_hidden()
        playwright.expect(viewer).to_have_class(re.compile(r"\bbp-dag-has-selection\b"))
        playwright.expect(viewer).to_have_attribute("data-map-start", "algebra/result")
        # Following the name opens the statement that formalizes it.
        name.click()
        playwright.expect(viewer).to_have_attribute("data-map-start", "algebra/base")
        playwright.expect(card).to_be_hidden()

