from __future__ import annotations

import dataclasses
import errno
import hashlib
import html
import json
import logging
import os
import re
import shutil
import stat
import subprocess
import threading
import tracemalloc
import unicodedata
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
from pathlib import Path, PurePosixPath
from types import SimpleNamespace
from urllib.parse import parse_qs, unquote, urlsplit
from xml.etree import ElementTree

import pytest
import html5lib
from mkdocs.utils.meta import get_data

import autoform_cli._repository as repository_module
import autoform_cli.audit as audit_module
import autoform_cli.lean as lean_module
import autoform_cli.ui._assets as assets_module
import autoform_cli.ui.book_order as book_order_module
import autoform_cli.ui.capture as capture_module
import autoform_cli.ui.coverage_view as coverage_view_module
import autoform_cli.ui.landing as landing_module
import autoform_cli.ui.lean_blocks as lean_blocks_module
import autoform_cli.ui.markdown_html as markdown_html_module
import autoform_cli.ui.page_links as page_links_module
import autoform_cli.ui.render as render_module
import autoform_cli.ui.site_files as site_files_module
import autoform_cli.ui.site_output as site_output_module
import autoform_cli.ui.statement_box as statement_box_module
import autoform_cli.ui.titles as titles_module
from autoform_cli import _directory_binding as directory_binding_module
from autoform_cli import annotation_writer
from autoform_cli.__main__ import main
from autoform_cli._repository import _normalize_remote
from autoform_cli._tree_snapshot import TreeChangedError, TreeSnapshot
from autoform_cli.audit import audit_blueprint
from autoform_cli.coverage import COVERAGE_DISPOSITIONS, COVERAGE_SCHEMA, CoverageEntry, CoverageSummary
from autoform_cli.graph import UNREAD_FACTS, Graph, Node, PublicationError, atlas_omissions, load_graph
from autoform_cli.lean import PUBLICATION_MANIFEST, LeanSourceError
from autoform_cli.markdown import site_converter
from autoform_cli.status import INVENTORY_STATES, MEANINGS, STATES, derive
from autoform_cli.ui import dag_viewer, graph_pages, project_map, site_index
from autoform_cli.ui.graph_views import project_view
from autoform_cli.ui.book_order import _dependency_sorted
from autoform_cli.ui.coverage_view import _COVERAGE_SUMMARY_ORDER
from autoform_cli.ui.landing import _completion_percentage, _document_body
from autoform_cli.ui.markdown_html import _protect_markdown_in_html
from autoform_cli.ui.render import (
    publication_source_revision,
    render_site,
)
from autoform_cli.ui.titles import _display_title, _first_h1
from tests.dom_fixture import NODE, check_jsdom
from tests.facts_fixture import annotated_text, edit_annotated, move_annotated, write_annotated
from tests.style_fixture import contrast, styled
from tests.test_lean_sources import _git_commit
from tests.ui.test_integrated_publication import _decoded_relations
from tests.unexaminable import unexaminable


def _project(tmp_path: Path) -> Path:
    project = tmp_path / "project"
    roadmap = project / "blueprint" / "roadmap"
    roadmap.mkdir(parents=True)
    (project / "Project").mkdir()
    (project / "Project" / "Basic.lean").write_text(
        "namespace Project\n\ndef Base : Nat := 0\n\ntheorem top : True := trivial\n\nend Project\n",
        encoding="utf-8",
    )
    (project / "blueprint" / "README.md").write_text(
        "---\nkind: blueprint\n---\n\n# Overview\n\n- [Roadmap](roadmap/README.md)\n",
        encoding="utf-8",
    )
    (roadmap / "README.md").write_text(
        "---\n---\n\n# Roadmap\n\n"
        "This chapter develops the base object before the main result.\n\n"
        "## Definitions\n\n- [Base](base.md)\n\n"
        "## Results\n\n- [Top](top.md)\n",
        encoding="utf-8",
    )
    write_annotated(
        roadmap / "base.md",
        "---\ndeclaration: def\nstatement: formalized\nlean: Project.Base\n---\n\n"
        "# Base\n\nThe base object.\n\n## Depends on\n\nThis node has no prerequisites.\n",
    )
    write_annotated(
        roadmap / "top.md",
        "---\ndeclaration: theorem\nstatement: formalized\nproof: formalized\n"
        "lean: Project.top\ndiscussion: 42\n---\n\n"
        "# Top\n\nThe main result.\n\n## Sources\n\n- [Paper](../sources.md)\n\n"
        "## Depends on\n\n- [Base](base.md)\n",
    )
    coverage = project / "blueprint" / "coverage" / "README.md"
    coverage.parent.mkdir(exist_ok=True)
    coverage.write_text(
        "# Coverage\n\n"
        "| Area | Coverage | Evidence |\n"
        "| --- | --- | --- |\n"
        "| Project scope | MAPPED | Source audit pending |\n",
        encoding="utf-8",
    )
    return project


_REPOSITORY = "https://github.com/owner/repo"
#: The annotations `_project`'s two articles keep their facts in, which every inventory lists as graph input.
_PROJECT_ANNOTATIONS = {
    "links/roadmap/_defaults.json": "graph-input",
    "links/roadmap/base.jsonl": "graph-input",
    "links/roadmap/top.jsonl": "graph-input",
}


def _page_html(page: str) -> str:
    """A page render wrote, converted as the site converts it, in Material's content column."""
    return f'<article class="md-content__inner md-typeset">{site_converter().convert(get_data(page)[0])}</article>'


def _commit_project(project: Path) -> str:
    subprocess.run(["git", "init", "-q"], cwd=project, check=True)
    return _git_commit(project, "fixture")


def _render(tmp_path: Path, **kwargs):
    project = _project(tmp_path)
    report = render_site(
        project / "blueprint",
        tmp_path / "out",
        lean_root=project,
        repository_url="https://github.com/owner/repo",
        ref=_commit_project(project),
        **kwargs,
    )
    return project, report


def test_render_writes_a_derived_tree_and_leaves_the_vault_alone(tmp_path: Path) -> None:
    project, report = _render(tmp_path)
    out = tmp_path / "out"

    assert report.nodes == 2
    assert report.linked == 2
    assert report.unresolved == []
    # Progress belongs to the integrated mathematical site, not a separate page.
    assert not (out / "progress.md").exists()
    assert not (out / "book.md").exists()
    assert (out / "dependencies.html").is_file()
    assert (out / "dependencies.json").is_file()
    assert (out / "dependencies/chapters/roadmap.html").is_file()
    assert (out / "dependencies/chapters/roadmap.json").is_file()
    assert not (out / "dependencies/nodes").exists()
    assert (out / "dependencies/full.html").is_file()
    # Only the old full page read this payload, and it now redirects.
    assert not (out / "dependencies/full.json").exists()
    assert (out / "dependencies/index.json").is_file()
    assert (out / "stylesheets/blueprint.css").is_file()
    assert (out / "stylesheets/blueprint-dag.css").is_file()
    assert (out / "javascripts/blueprint-mermaid.js").is_file()
    assert (out / "javascripts/blueprint-dag.js").is_file()
    assert (out / PUBLICATION_MANIFEST).is_file()
    # Nodes are absorbed into their chapter, not published one page each.
    assert not (out / "wiki/base.md").exists()
    assert not (out / "wiki/top.md").exists()
    # The source vault keeps no generated files.
    assert not (project / "blueprint" / "dependencies.md").exists()
    assert "## Depends on" in (project / "blueprint/roadmap/top.md").read_text(encoding="utf-8")

    graph_pages = [out / "dependencies.html", *(out / "dependencies").rglob("*.html")]
    for graph_page in [page for page in graph_pages if page != out / site_files_module.MAP_PAGE]:
        document = graph_page.read_text(encoding="utf-8")
        # An old dependency page only sends its visitors on to the book: no explorer and no data of its own.
        assert document.count('class="bp-dag-viewer"') == 1 and "data-graph-src" not in document
        assert "```mermaid" not in document
        assert "blueprint-mermaid.js" not in document
        assert "blueprint-dag.js" not in document
        assert 'class="bp-reading-source"' not in document and 'class="mermaid' not in document
        assert "location.replace(" in document and '<meta http-equiv="refresh"' in document

    project_page = (out / "dependencies.html").read_text(encoding="utf-8")
    assert 'data-page-href="wiki/index.html"' in project_page
    assert "data-search-src" not in project_page  # Material reserves and strips this prefix.
    assert "Explore all nodes" not in project_page
    project_payload = json.loads((out / "dependencies.json").read_text(encoding="utf-8"))
    assert project_payload["title"] == "Roadmap"
    chapter_payload = json.loads(
        (out / "dependencies/chapters/roadmap.json").read_text(encoding="utf-8")
    )
    # The book names the scope by the payload's bare title.
    assert chapter_payload["title"] == "Top level"
    assert chapter_payload["view"]["breadcrumbs"][-1] == {"label": "Top level", "url": None}
    full_page = (out / "dependencies/full.html").read_text(encoding="utf-8")
    assert 'data-page-href="../wiki/index.html"' in full_page
    # Bare pages MkDocs copies as they are, outside site search.
    assert full_page.startswith("<!doctype html>") and project_page.startswith("<!doctype html>")
    search_index = json.loads((out / "dependencies/index.json").read_text(encoding="utf-8"))
    assert len(search_index["nodes"]) == 3
    assert search_index["schema"] == "autoform-dag-search/v1"
    records = {node["id"]: node for node in search_index["nodes"]}
    # Canonical routes carry the full mathematics, so a routed row repeats no context URL.
    assert "url" not in records["roadmap"] and "url" not in records["top"]
    assert records["roadmap"]["route"] == "../wiki/index.html"
    assert records["roadmap"]["scope"] == "roadmap"
    assert records["top"]["route"] == "../wiki/index.html#top"
    assert records["top"]["scope"] == "roadmap" and type(records["top"]["parent"]) is int
    assert search_index["nodes"][records["top"]["parent"]]["id"] == "roadmap"
    assert _decoded_relations(search_index) == [["base", "top", 1, 0]]
    chapter = (out / "wiki/README.md").read_text(encoding="utf-8")
    assert chapter.count('class="bp-reading-source"') == chapter.count('class="bp-dag-viewer"') == 1
    assert "This chapter develops the base object before the main result." in chapter
    assert 'data-autoform-node-id="top"' in chapter and 'id="top"' in chapter
    assert 'data-page-href="index.html"' in chapter


def test_the_root_explorer_takes_the_roadmap_root_title(tmp_path: Path) -> None:
    """A two-chapter thesis is not "All mathematics": the root explorer is named for its roadmap.

    The root's own articles are its top level, so their topic and page are not
    named for the roadmap a second time.
    """
    project = _project(tmp_path)
    _edit(project / "blueprint/roadmap/README.md", "# Roadmap", "# Learning theory")
    out = tmp_path / "out"

    render_site(project / "blueprint", out, lean_root=project)

    project_payload = json.loads((out / "dependencies.json").read_text(encoding="utf-8"))
    chapter_payload = json.loads((out / "dependencies/chapters/roadmap.json").read_text(encoding="utf-8"))
    assert project_payload["title"] == "Learning theory"
    assert [node["title"] for node in project_payload["nodes"]] == ["Top level"]
    assert chapter_payload["title"] == "Top level"
    crumbs = [crumb["label"] for crumb in chapter_payload["view"]["breadcrumbs"]]
    assert crumbs == ["Book", "Learning theory", "Top level"]


def test_a_standalone_graph_page_keeps_its_keyboard_accessible_legend(tmp_path: Path) -> None:
    """Every graph page carried a disclosure captioned "What the colours mean".

    That is a headline-sized row, under every diagram, for a question a reader
    asks once. The legend is the same; only its trigger shrank. It has to open
    without script and by keyboard, so it is a real button revealed on
    :focus-within rather than a hover-only span.
    """
    project = _project(tmp_path)
    graph = load_graph(project / "blueprint")
    graph_pages.write_graph_pages(graph, derive(graph), tmp_path / "out", node_links=lambda _page, _ids: {})
    page = (tmp_path / "out/dependencies/chapters/roadmap.md").read_text(encoding="utf-8")

    assert "<summary>What the colours mean</summary>" not in page
    assert '<details class="bp-legend"' not in page
    assert 'class="bp-legend-icon"' in page
    # The legend itself is still there, just not laid out on the page.
    assert 'class="bp-legend-grid"' in page
    assert page.index("bp-legend-icon") < page.index("bp-dag-viewer")
    assert "<button" in page and 'aria-describedby="bp-legend-note"' in page
    shown = styled(
        _page_html(page),
        """
        const note = document.getElementById("bp-legend-note"), shown = () => window.getComputedStyle(note).visibility;
        const before = shown();
        document.querySelector("button.bp-legend-icon").focus();
        // jsdom keeps an element's computed style until the DOM changes, and focus changes none.
        document.body.setAttribute("data-focused", "");
        return [before, shown()];
        """,
    )
    assert shown == ["hidden", "visible"]


def test_the_site_stylesheet_leaves_the_explorer_to_its_own_rules() -> None:
    """The explorer carries its own CSS, and site rules for it filled in what that CSS left unset.

    A leftover canvas rule took one-finger scrolling from the landing map and
    stretched the drawing away from the node buttons on short screens.
    """
    css = re.sub(r"/\*.*?\*/", "", render_module._stylesheet(), flags=re.DOTALL)
    assert [selector for selector in re.findall(r"([^{}]+)\{", css) if ".bp-dag-" in selector] == []


@pytest.mark.parametrize("text", ["no marker\n", "MARKER, MARKER\n"], ids=("missing", "repeated"))
def test_a_packaged_asset_holding_a_marker_other_than_once_stops_the_build(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, text: str
) -> None:
    """Render fills each marker in a packaged asset, such as the status rules in blueprint.css, exactly once. An
    asset that lost a marker, or holds one twice, stops the build instead of publishing the marker or a gap."""
    (tmp_path / "site.css").write_text(text, encoding="utf-8")
    monkeypatch.setattr(assets_module, "_ASSET_DIR", tmp_path)
    with pytest.raises(PublicationError, match=f"site.css holds the marker MARKER {text.count('MARKER')} times"):
        assets_module._filled_asset("site.css", MARKER="value")


def test_a_packaged_asset_is_filled_in_one_pass_without_an_editors_byte_order_mark(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Markers are counted and filled in the asset as packaged, so a value holding another marker's name stays as it
    is, whatever order the values come in; a byte order mark an editor added, and CRLF line ends, never reach the
    site."""
    (tmp_path / "site.css").write_bytes(b"\xef\xbb\xbfFIRST\r\nSECOND\r\n")
    monkeypatch.setattr(assets_module, "_ASSET_DIR", tmp_path)
    assert assets_module._filled_asset("site.css", FIRST="SECOND", SECOND="FIRST") == "SECOND\nFIRST\n"
    assert assets_module._filled_asset("site.css", SECOND="FIRST", FIRST="SECOND") == "SECOND\nFIRST\n"


@pytest.mark.parametrize("order", [("STATE", "STATE_RULES"), ("STATE_RULES", "STATE")], ids=("short", "long"))
def test_a_marker_inside_a_longer_one_is_not_read_there(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, order: tuple[str, str]
) -> None:
    """A marker inside a longer one, such as STATE in STATE_RULES, is not read there, whatever order the values come
    in: an asset holding each once is filled, and one holding STATE only inside STATE_RULES stops the build instead
    of publishing STATE_RULES cut short or dropping STATE's value."""
    values = {marker: f"<{marker.lower()}>" for marker in order}
    (tmp_path / "both.css").write_text("A: STATE\nB: STATE_RULES\n", encoding="utf-8")
    (tmp_path / "inside.css").write_text("B: STATE_RULES\n", encoding="utf-8")
    monkeypatch.setattr(assets_module, "_ASSET_DIR", tmp_path)
    assert assets_module._filled_asset("both.css", **values) == "A: <state>\nB: <state_rules>\n"
    with pytest.raises(PublicationError, match="inside.css holds the marker STATE 0 times"):
        assets_module._filled_asset("inside.css", **values)


@pytest.mark.parametrize(("contents", "problem"), [(None, "is unavailable"), (b"\xff\n", "is not UTF-8")])
def test_a_packaged_asset_render_cannot_read_stops_the_build(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, contents: bytes | None, problem: str
) -> None:
    """A missing asset, or one that is not UTF-8, stops the build with a PublicationError naming it, which the
    command line prints as an error, not with a traceback."""
    if contents is not None:
        (tmp_path / "site.css").write_bytes(contents)
    monkeypatch.setattr(assets_module, "_ASSET_DIR", tmp_path)
    with pytest.raises(PublicationError, match=f"packaged render asset {problem}: site.css"):
        assets_module._static_asset("site.css")


@pytest.mark.parametrize("node_count", (2, 502), ids=("small", "large"))
def test_small_and_large_chapters_use_the_same_json_payload(
    tmp_path: Path,
    node_count: int,
) -> None:
    blueprint = tmp_path / "blueprint"
    chapter = blueprint / "roadmap/large"
    chapter.mkdir(parents=True)
    (blueprint / "README.md").write_text("# Book\n\n- [Roadmap](roadmap/README.md)\n", encoding="utf-8")
    (blueprint / "roadmap/README.md").write_text("# Roadmap\n\n- [Large](large/README.md)\n", encoding="utf-8")
    (chapter / "README.md").write_text("# Large chapter\n", encoding="utf-8")
    coverage = blueprint / "coverage/README.md"
    coverage.parent.mkdir()
    coverage.write_text(
        "# Coverage\n\n| Area | Coverage | Evidence |\n| --- | --- | --- |\n"
        "| Large | MAPPED | Synthetic scale fixture |\n",
        encoding="utf-8",
    )
    for index in range(node_count):
        dependency = (
            f"\n## Depends on\n\n- [Previous](node-{index - 1}.md)\n"
            if index
            else "\n## Depends on\n\nNo prerequisites.\n"
        )
        write_annotated(
            chapter / f"node-{index}.md",
            f"---\ndeclaration: theorem\n---\n\n# Node {index}\n" + dependency,
        )

    render_site(blueprint, tmp_path / "out")

    page = (tmp_path / "out/dependencies/chapters/large.html").read_text(encoding="utf-8")
    assert 'data-page-href="../../wiki/large/index.html"' in page
    assert "data-graph-src" not in page
    assert "```mermaid" not in page
    assert "blueprint-dag.js" not in page
    # The chapter's book page reads this payload.
    assert 'data-graph-src="../../dependencies/chapters/large.json"' in (
        tmp_path / "out/wiki/large/README.md"
    ).read_text(encoding="utf-8")
    payload = json.loads((tmp_path / "out/dependencies/chapters/large.json").read_text(encoding="utf-8"))
    assert len(payload["nodes"]) == node_count
    index = json.loads((tmp_path / "out/dependencies/index.json").read_text(encoding="utf-8"))
    assert payload["edges"] == [] and len(index["relations"]) == node_count - 1


def test_the_structure_compatibility_page_opens_the_book(tmp_path: Path) -> None:
    """Hierarchy has one public UI, rather than a second repository-sized tree."""
    _render(tmp_path)
    page = (tmp_path / "out/structure.html").read_text(encoding="utf-8")
    summary = (tmp_path / "out/SUMMARY.md").read_text(encoding="utf-8")

    assert not (tmp_path / "out/structure.md").exists()
    assert '<p><a href="wiki/index.html">Structure</a> has moved.</p>' in page
    assert "bp-tree" not in page and "data-autoform-node-id" not in page
    assert "Base" not in page and "Top" not in page
    assert "Browse all mathematics" not in summary
    assert "Vault structure" not in summary


def test_the_book_publishes_under_wiki_and_its_old_addresses_only_redirect(tmp_path: Path) -> None:
    """One address per statement: the book's pages publish under wiki/, and
    roadmap/, where they were, holds only a stub at each page's old address.
    No Markdown page sits beside a stub, which MkDocs' strict build refuses.
    The stubs are in publication.json's files and in the published paths, and
    not among the vault paths render writes over, so no authored page reads as
    generated. An absorbed leaf keeps an anchor on its chapter page, and each
    statement links to its own file in the repository.
    """
    project, report = _render(tmp_path)
    out = tmp_path / "out"
    chapter = (out / "wiki/README.md").read_text(encoding="utf-8")

    assert [path.relative_to(out).as_posix() for path in (out / "roadmap").rglob("*")] == ["roadmap/index.html"]
    for stub in out.rglob("*.html"):
        assert not stub.with_suffix(".md").exists(), stub
        assert not (stub.name == "index.html" and (stub.parent / "README.md").exists()), stub
    assert not [warning for warning in report.warnings if "itself, so the site leaves this" in warning]
    manifest = json.loads((out / PUBLICATION_MANIFEST).read_text(encoding="utf-8"))
    assert {"roadmap/index.html", "wiki/README.md", "dependencies.html", "structure.html"} <= set(manifest["files"])
    assert manifest["inventory"]["published"]["roadmap/README.md"] == "wiki/index.html"
    assert manifest["inventory"]["published"]["roadmap/top.md"] == "wiki/index.html#top"
    graph = load_graph(project / "blueprint")
    published = set(site_files_module._published_paths(graph))
    assert {"roadmap/index.html", "wiki/README.md", "dependencies.html", "structure.html"} <= published
    assert {path.relative_to(out).as_posix() for path in out.rglob("*") if path.is_file()} - published <= {
        "README.md", "coverage/README.md"
    }
    written_over = set(site_files_module._site_paths(graph))
    assert "roadmap/README.md" in written_over and not {"roadmap/index.html", "wiki/README.md"} & written_over
    summary = (out / "SUMMARY.md").read_text(encoding="utf-8")
    assert "Markdown source" not in summary
    assert summary.startswith("---\nsearch:\n  exclude: true\n---\n")
    assert 'id="top"' in chapter
    assert "blueprint/roadmap/top.md" in chapter


def test_a_stub_names_its_book_page_in_its_link_canonical_refresh_and_script(tmp_path: Path) -> None:
    """The link, the canonical, the refresh, the script's target and the router's
    marker are one relative link to the page now at the old address, with no
    noindex beside them; the title and the link are escaped."""
    _render(tmp_path)
    out = tmp_path / "out"
    for relative, href, title in (
        ("roadmap/index.html", "../wiki/index.html", "Roadmap"),
        ("dependencies.html", "wiki/index.html", "Dependency explorer"),
        ("dependencies/full.html", "../wiki/index.html", "Dependency explorer"),
        ("structure.html", "wiki/index.html", "Structure"),
    ):
        text = (out / relative).read_text(encoding="utf-8")
        tree = html5lib.parse(text, treebuilder="etree", namespaceHTMLElements=False)
        assert tree.find(".//title").text == f"Moved: {title}"
        assert [link.get("href") for link in tree.iter("link") if link.get("rel") == "canonical"] == [href]
        assert [link.get("href") for link in tree.iter("a")] == [href]
        (marker,) = [div for div in tree.iter("div") if div.get("class") == "bp-dag-viewer"]
        assert marker.get("data-page-href") == href and marker.get("hidden") is not None
        (script,) = [element for element in tree.iter("script")]
        assert json.loads(re.search(r'new URL\(("[^"]*"),location\.href\)', script.text)[1]) == href
        assert "to.hash=location.hash" in script.text
        (refresh,) = [element for element in tree.iter("meta") if element.get("http-equiv") == "refresh"]
        assert refresh.get("content") == f"0; url={href}"
        assert "noindex" not in text
        assert ((out / relative).parent / href).parent.joinpath("README.md").is_file()
    # The old map's address names the book's root page the same way, with no marker: the router loads it, and its
    # script maps the map's fragment to a node rather than keeping it.
    text = (out / site_files_module.MAP_PAGE).read_text(encoding="utf-8")
    tree = html5lib.parse(text, treebuilder="etree", namespaceHTMLElements=False)
    href = "../../wiki/index.html"
    assert tree.find(".//title").text == "Moved: Project map"
    assert [link.get("href") for link in tree.iter("link") if link.get("rel") == "canonical"] == [href]
    assert [link.get("href") for link in tree.iter("a")] == [href]
    assert not [div for div in tree.iter("div") if div.get("class") == "bp-dag-viewer"]
    (script,) = [element for element in tree.iter("script")]
    assert json.loads(re.search(r'new URL\(("[^"]*"),location\.href\)', script.text)[1]) == href
    assert "to.hash=location.hash" not in script.text and "node:id" in script.text
    (refresh,) = [element for element in tree.iter("meta") if element.get("http-equiv") == "refresh"]
    assert refresh.get("content") == f"0; url={href}"

    stub = graph_pages.write_moved(tmp_path / "x/a b/README.md", tmp_path / "x/wiki/c\"d</script>.md", "<b>&</b>")
    text = stub.read_text(encoding="utf-8")
    assert stub == tmp_path / "x/a b/index.html"
    assert "<b>" not in text and "<title>Moved: &lt;b&gt;&amp;&lt;/b&gt;</title>" in text
    assert 'href="../wiki/c%22d%3C/script%3E.html"' in text and "</script>.html" not in text


def test_a_figure_under_roadmap_publishes_under_wiki_and_every_link_to_it_follows(tmp_path: Path) -> None:
    """A static file under roadmap/ publishes only under wiki/, with no copy left at its old address, and a page
    outside the book names it there in an inline image, keeping the image's title, and in a link. The chapter's own
    image of it, beside it in the book, stays as written."""
    project = _project(tmp_path)
    blueprint = project / "blueprint"
    (blueprint / "roadmap/figures").mkdir()
    (blueprint / "roadmap/figures/fig.png").write_bytes(b"\x89PNG\r\n\x1a\n")
    _edit(blueprint / "roadmap/README.md", "## Definitions\n", "![chart](figures/fig.png)\n\n## Definitions\n")
    (blueprint / "guide.md").write_text(
        '# Guide\n\n![fig](roadmap/figures/fig.png "A figure") and [the figure](roadmap/figures/fig.png).\n',
        encoding="utf-8",
    )

    render_site(blueprint, tmp_path / "out", lean_root=project)
    out = tmp_path / "out"

    assert (out / "wiki/figures/fig.png").read_bytes() == b"\x89PNG\r\n\x1a\n"
    assert not (out / "roadmap/figures").exists()
    assert '![fig](wiki/figures/fig.png "A figure") and [the figure](wiki/figures/fig.png).' in (
        out / "guide.md"
    ).read_text(encoding="utf-8")
    assert "![chart](figures/fig.png)" in (out / "wiki/README.md").read_text(encoding="utf-8")


@pytest.mark.parametrize(
    ("written", "published"),
    [
        # A destination that already lands on its file keeps its bytes, however it is spelled.
        pytest.param("![Hasse](Hasse%20diagram.png)", None, id="unmoved-space"),
        pytest.param("![a](a%23b.png) and [b](./a%23b.png)", None, id="unmoved-encoded-hash"),
        pytest.param("| x | ![a](a%7Cb.png) |", None, id="unmoved-pipe-in-a-table"),
        # A moved one is written percent-encoded, as a node's link is.
        pytest.param("![a](roadmap/figs/a%23b.png)", "![a](wiki/figs/a%23b.png)", id="moved-encoded-hash"),
        pytest.param(
            "[![a](fig%5D.png)](roadmap/notes.md)", "[![a](fig%5D.png)](wiki/notes.md)", id="encoded-bracket-inside"
        ),
        # Read as the site reads them: a label's brackets nest to any depth, a bare destination holds spaces and
        # parentheses that balance, and a title needs no space before it.
        pytest.param(
            "[![Plot on [0,1]](roadmap/ch/plot.png)](roadmap/ch/plot.pdf)",
            "[![Plot on [0,1]](wiki/ch/plot.png)](wiki/ch/plot.pdf)",
            id="nested-brackets",
        ),
        pytest.param("[the poster](roadmap/ch/my poster.pdf)", "[the poster](wiki/ch/my%20poster.pdf)", id="space"),
        pytest.param("![f](roadmap/ch/fig((1)).png)", "![f](wiki/ch/fig%28%281%29%29.png)", id="nested-parentheses"),
        pytest.param('![a](roadmap/fig.png"A figure")', '![a](wiki/fig.png"A figure")', id="title-without-space"),
        # A definition in a list item's indented continuation moves; indented code holds none.
        pytest.param(
            "1. Read.\n\n    See [the poster][p].\n\n    [p]: roadmap/ch/poster.pdf\n",
            "1. Read.\n\n    See [the poster][p].\n\n    [p]: wiki/ch/poster.pdf\n",
            id="definition-in-an-item",
        ),
        pytest.param(
            "- Outer\n    - [r]: roadmap/ch/fig.png\n\n![f][r]\n",
            "- Outer\n    - [r]: wiki/ch/fig.png\n\n![f][r]\n",
            id="definition-in-a-nested-item",
        ),
        pytest.param("Text.\n\n    [p]: roadmap/ch/poster.pdf\n", None, id="indented-code"),
    ],
)
def test_a_link_from_outside_the_book_follows_its_file_however_it_is_written(
    tmp_path: Path, written: str, published: str | None
) -> None:
    """A page outside the book names a file under roadmap/ under wiki/, in any
    form the site reads as a link, an image or a definition; one whose file
    did not move stays as written."""
    from autoform_cli.ui.page_links import _rewrite_links

    blueprint = tmp_path / "blueprint"
    rewritten = _rewrite_links(
        written,
        source_dir=blueprint,
        page=tmp_path / "out/guide.md",
        blueprint=blueprint,
        destination=tmp_path / "out",
        node_sources={},
        targets={},
    )

    assert rewritten == (written if published is None else published)


@pytest.mark.parametrize("suffix", [".md", ".markdown", ".mdown", ".mkdn", ".mkd"])
def test_a_folder_readme_in_any_page_suffix_keeps_its_old_index_address(tmp_path: Path, suffix: str) -> None:
    """MkDocs publishes a README in any page suffix as its folder's index.html, so that is the old address its stub
    takes, and the address a link to it names."""
    readme = PurePosixPath("roadmap/notes", f"README{suffix}")

    assert graph_pages.moved_path(readme) == PurePosixPath("roadmap/notes/index.html")
    assert graph_pages._published_link(tmp_path / "wiki/notes" / readme.name, tmp_path / "a.html") == (
        "wiki/notes/index.html"
    )
    stub = graph_pages.write_moved(tmp_path / readme, tmp_path / "wiki/notes" / readme.name, "Notes")
    assert stub == tmp_path / "roadmap/notes/index.html"
    assert '<a href="../../wiki/notes/index.html">Notes</a>' in stub.read_text(encoding="utf-8")


@pytest.mark.parametrize("folder", ["wiki", "Wiki"])
def test_an_authored_wiki_folder_is_refused(tmp_path: Path, folder: str) -> None:
    """The book publishes under wiki/, so check names an authored wiki/ folder,
    in any case, as a stop, and render refuses it."""
    project = _project(tmp_path)
    (project / "blueprint" / folder).mkdir()
    (project / "blueprint" / folder / "x.md").write_text("# X\n", encoding="utf-8")
    expected = (
        "wiki: is a directory, where autoform render publishes the book; rename it"
        if folder == "wiki"
        else "refusing blueprint path Wiki: it differs only in case from the generated wiki"
    )

    issues = render_module.publication_issues(load_graph(project / "blueprint"), project / "blueprint")
    assert any(expected in issue and issue.endswith("autoform render stops until this is fixed") for issue in issues)
    with pytest.raises(PublicationError) as refused:
        render_site(project / "blueprint", tmp_path / "out", lean_root=project)
    assert any(expected in issue for issue in refused.value.issues)


def test_check_gives_the_verdicts_it_gave_before_the_book_moved_to_wiki(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """Check resolves the pages' links with the vault as the site's root, so a book target is a path under
    blueprint/wiki/ that the vault does not hold. Its verdicts are the ones it gave before the book moved there: a
    citation into a chapter README, with or without a section, a link to a page or a statement under roadmap/, and
    links that resolve nowhere get no warning, and a link into a hidden path keeps its warning. The expected output is
    what check printed for this vault at e45656681, the commit before the move. The site links the same targets
    under wiki/."""
    project = _project(tmp_path)
    blueprint = project / "blueprint"
    (blueprint / "sources.md").write_text("# Sources\n\nThe paper.\n", encoding="utf-8")
    (blueprint / "roadmap/.draft.md").write_text("# Draft\n", encoding="utf-8")
    (blueprint / "roadmap/notes.md").write_text(
        "# Notes\n\nSee [the results](README.md#results), [the base](base.md), [the top](top.md#top), "
        "[a missing page](missing.md), [a missing section](README.md#nowhere) and [a draft](.draft.md).\n",
        encoding="utf-8",
    )
    (blueprint / "guide.md").write_text(
        "# Guide\n\nStart at [the definitions](roadmap/README.md#definitions) or [the notes](roadmap/notes.md).\n",
        encoding="utf-8",
    )

    assert main(["check", str(blueprint)]) == 0
    assert capsys.readouterr().out.splitlines() == [
        "OK: 4 articles, 1 dependencies",
        "    2 fully proved",
        (
            "warning: notes: links to '.draft.md', which is hidden or in a folder the site leaves out, so the site "
            "keeps only the link's text"
        ),
    ]
    render_site(blueprint, tmp_path / "out", lean_root=project)
    assert "See [the results](README.md#results), [the base](README.md#base), [the top](README.md#top), " in (
        tmp_path / "out/wiki/notes.md"
    ).read_text(encoding="utf-8")
    assert "Start at [the definitions](wiki/README.md#definitions) or [the notes](wiki/notes.md)." in (
        tmp_path / "out/guide.md"
    ).read_text(encoding="utf-8")


def test_a_citation_into_a_chapter_readme_keeps_its_verdict_and_follows_the_book(tmp_path: Path) -> None:
    """A page outside the book that links a chapter's README, as a source page
    does, gets the same verdict from check, and the site links the chapter's
    page under wiki/, anchor and all."""
    project = _project(tmp_path)
    blueprint = project / "blueprint"
    (blueprint / "notes.md").write_text("# Notes\n\nSee [the results](roadmap/README.md#results).\n", encoding="utf-8")

    issues = render_module.publication_issues(load_graph(blueprint), blueprint)
    render_site(blueprint, tmp_path / "out", lean_root=project)

    assert not [issue for issue in issues if "notes.md" in issue]
    assert "[the results](wiki/README.md#results)" in (tmp_path / "out/notes.md").read_text(encoding="utf-8")


def test_the_site_carries_its_own_mark(tmp_path: Path) -> None:
    """The logo is generated, so a project never has to commit a binary for it.

    Both `logo` and `favicon` in the template name this path, so a build that
    stopped writing it would fall back to Material's default without failing.
    """
    _render(tmp_path)
    mark = tmp_path / "out/assets/autoform.svg"

    assert mark.is_file()
    root = ElementTree.fromstring(mark.read_text(encoding="utf-8"))
    assert root.get("viewBox") == "0 0 48 48"
    # Square, so it is not letterboxed in the header or the favicon slot.
    assert root.get("width") == root.get("height")
    assert root.find("{http://www.w3.org/2000/svg}title").text == "Autoform"


def _project_book_links(out: Path) -> set[str]:
    """The book pages the index opens for the project payload's chapters, from the site's root."""
    project = json.loads((out / graph_pages.PROJECT_PAYLOAD).read_text(encoding="utf-8"))
    chapters = {node["id"].removeprefix("scope:") for node in project["nodes"] if node["kind"] == "scope"}
    index = json.loads((out / graph_pages.SEARCH_INDEX).read_text(encoding="utf-8"))
    return {
        os.path.normpath(os.path.join("dependencies", record["route"])).replace(os.sep, "/")
        for record in index["nodes"]
        if record["id"] in chapters and isinstance(record.get("route"), str)
    }


def test_the_home_page_and_legacy_entrance_share_canonical_book_routes(tmp_path: Path) -> None:
    """The landing page reads the project payload, and the old entrance redirects to its book route.

    A project-view node is a chapter, so its id is namespaced `scope:<group>`,
    and only the old explorer stripped that before naming the page. The old home
    preview asked for `dependencies/chapters/scope:<group>.html`, which is nothing.
    """
    _render(tmp_path)
    out = tmp_path / "out"

    overview = (out / "README.md").read_text(encoding="utf-8")
    dependencies = (out / "dependencies.html").read_text(encoding="utf-8")
    assert 'data-graph-src="dependencies.json"' in overview
    assert "data-graph-src" not in dependencies
    assert overview.count("blueprint-dag.js") == 1
    assert 'class="bp-reading-source"' in overview
    assert 'data-page-href="index.html"' in overview
    assert 'data-page-href="wiki/index.html"' in dependencies
    links = _project_book_links(out)
    assert links == {"wiki/index.html"}
    for link in links:
        assert out / unquote(link) in _published_pages(out), f"home page links to a missing page: {link}"


def test_the_home_page_project_explorer_survives_named_chapters(tmp_path: Path) -> None:
    """The flat project exercises the `or 'roadmap'` fallback, not the prefix."""
    project = _project(tmp_path)
    chapter = project / "blueprint" / "roadmap" / "structure"
    chapter.mkdir()
    (chapter / "README.md").write_text(
        "---\n---\n\n# Structure\n\nA named chapter.\n\n## Results\n\n- [Side](side.md)\n",
        encoding="utf-8",
    )
    write_annotated(
        chapter / "side.md",
        "---\ndeclaration: theorem\nstatement: formalized\nlean: Project.top\n---\n\n"
        "# Side\n\nA statement in a named chapter.\n",
    )
    out = tmp_path / "out"

    render_site(project / "blueprint", out, lean_root=project)

    links = _project_book_links(out)
    assert "wiki/structure/index.html" in links
    assert not any("scope:" in link for link in links)
    for link in links:
        assert out / unquote(link) in _published_pages(out), f"home page links to a missing page: {link}"


def _published_pages(out: Path) -> set[Path]:
    """Where MkDocs, with ``use_directory_urls: false``, publishes each page, and the pages it copies as they are."""
    return {
        page.with_name("index.html") if page.stem in {"README", "index"} else page.with_suffix(".html")
        for page in out.rglob("*.md")
    } | set(out.rglob("*.html"))


def test_every_explorer_breadcrumb_reaches_a_published_page(tmp_path: Path) -> None:
    """MkDocs publishes ``README.md`` as ``index.html``.

    Breadcrumbs travel in the JSON payload, which MkDocs never rewrites, so
    the Book crumb that named ``README.html`` was dead on every explorer page.
    """
    project = _project(tmp_path)
    groups = project / "blueprint/roadmap/algebra/groups"
    groups.mkdir(parents=True)
    (groups.parent / "README.md").write_text("# Algebra\n\n- [Groups](groups/README.md)\n", encoding="utf-8")
    (groups / "README.md").write_text("# Groups\n\n- [Lemma](lemma.md)\n", encoding="utf-8")
    write_annotated(groups / "lemma.md", "---\ndeclaration: lemma\n---\n\n# Lemma\n\nA lemma.\n")
    out = tmp_path / "out"

    def book_crumbs() -> set[Path]:
        """Check that every explorer's crumbs are published, and say where its Book crumb leads."""
        # The whole-project map's data has a schema of its own.
        map_data = out / project_map.MAP_DIRECTORY
        payloads = [out / "dependencies.json", *(path for path in (out / "dependencies").rglob("*.json") if map_data not in path.parents)]
        payloads.remove(out / "dependencies/index.json")
        decoded = {payload: json.loads(payload.read_text(encoding="utf-8")) for payload in payloads}
        assert all(data.get("schema") in {dag_viewer.SCHEMA, site_index.WIKI_LINKS_SCHEMA} for data in decoded.values())
        assert decoded[out / graph_pages.WIKI_LINKS]["schema"] == site_index.WIKI_LINKS_SCHEMA
        payloads = [payload for payload, data in decoded.items() if data["schema"] == dag_viewer.SCHEMA]
        assert out / "dependencies/scopes/algebra/groups.json" in payloads
        crumbs = [
            (payload, crumb["label"], crumb["url"])
            for payload in payloads
            for crumb in decoded[payload]["view"]["breadcrumbs"]
            if crumb["url"] is not None
        ]
        assert sum(label == "Book" for _payload, label, _url in crumbs) == len(payloads)
        published = _published_pages(out)
        dead = [
            (payload.relative_to(out).as_posix(), label, url)
            for payload, label, url in crumbs
            if Path(os.path.normpath(payload.parent / unquote(url.partition("#")[0]))) not in published
        ]
        assert dead == []
        return {
            Path(os.path.normpath(payload.parent / unquote(url))) for payload, label, url in crumbs if label == "Book"
        }

    render_site(project / "blueprint", out, lean_root=project)

    # Every trail starts at the canonical mathematical contents, not at the home page.
    assert book_crumbs() == {out / "wiki/index.html"}
    # The app layout hides a section explorer's other links, so it carries one to the section's own page.
    section = json.loads((out / "dependencies/scopes/algebra/groups.json").read_text(encoding="utf-8"))
    assert section["view"]["book"] == "../../../wiki/algebra/groups/index.html"
    assert out / "wiki/algebra/groups/index.html" in _published_pages(out)
    # The root article is the contents page without root leaves too. With neither
    # there is no contents page, so trails start at home.
    for name in ("base.md", "top.md"):
        (project / "blueprint/roadmap" / name).unlink()
    render_site(project / "blueprint", out, lean_root=project)
    assert book_crumbs() == {out / "wiki/index.html"}
    (project / "blueprint/roadmap/README.md").unlink()
    render_site(project / "blueprint", out, lean_root=project)
    assert book_crumbs() == {out / "index.html"}


def _overview_roadmap(project: Path, index: str, topics: tuple[str, ...] = ("Algebra", "Topology")) -> None:
    """Give *project*'s roadmap a child topic, holding a lemma, for each of *topics*, and *index* after its page's
    title; its own statements go, so its page holds none."""
    roadmap = project / "blueprint/roadmap"
    for name in ("base.md", "top.md"):
        (roadmap / name).unlink()
    (roadmap / "README.md").write_text("# Roadmap\n\n" + index, encoding="utf-8")
    for title in topics:
        topic = roadmap / title.lower().replace(" ", "-")
        topic.mkdir()
        (topic / "README.md").write_text(f"# {title}\n\n- [Lemma](lemma.md)\n", encoding="utf-8")
        write_annotated(topic / "lemma.md", "---\ndeclaration: lemma\n---\n\n# Lemma\n\nA lemma.\n")


def _overview_mark(page: Path) -> tuple[bool, list[str], list[str]]:
    """Whether *page*'s reading carries the overview mark, the titles its frame's reader handles show, and the
    headings its frame keeps for a screen reader while the reader is folded."""
    text = page.read_text(encoding="utf-8")
    (source,) = re.findall(r'<div class="bp-reading-source"[^>]*>', text)
    handles = re.findall(
        r'<button type="button" class="bp-dag-sheet-handle" aria-hidden="true" tabindex="-1">'
        r'<span class="bp-dag-sheet-title">(.*?)</span></button>', text,
    )
    headings = re.findall(r'<h1 class="bp-dag-sr-only" hidden>(.*?)</h1>', text)
    return 'data-reader-overview=""' in source, handles, headings


def test_a_page_that_only_lists_its_child_topics_is_an_overview_from_its_first_paint(tmp_path: Path) -> None:
    """Render decides what the book's reader decided once its index arrived: a topic's page that holds only its title
    and headed lists of its child topics is an overview. Its reading carries the mark, and its frame the reader's
    handle with the title, which the first paint shows in place of the folded reader, and the heading that names the
    page to a screen reader meanwhile."""
    project = _project(tmp_path)
    _overview_roadmap(project, "## Topics\n\n- [Algebra](algebra/README.md)\n- [Topology](topology/README.md)\n")
    out = tmp_path / "out"

    render_site(project / "blueprint", out, lean_root=project)

    assert _overview_mark(out / "wiki/README.md") == (True, ["Roadmap"], ["Roadmap"])
    # A topic's page that holds a statement, and the home page, are read.
    assert _overview_mark(out / "wiki/algebra/README.md") == (False, [], [])
    assert _overview_mark(out / "README.md") == (False, [], [])
    # So is a page with a word of its own.
    _edit(project / "blueprint/roadmap/README.md", "## Topics", "Two subjects.\n\n## Topics")
    render_site(project / "blueprint", out, lean_root=project)
    assert _overview_mark(out / "wiki/README.md") == (False, [], [])


def test_an_overview_counts_every_child_topic_beyond_what_contents_first_shows(tmp_path: Path) -> None:
    """The book took a child index for navigation only when its outline showed every topic listed, and the outline
    shows its first 120 entries, so a topic whose children fell past them, as more than 120 always do, was never an
    overview. Render counts them all."""
    topics = tuple(f"Topic {number:03d}" for number in range(121))
    project = _project(tmp_path)
    links = "".join(f"- [{title}]({title.lower().replace(' ', '-')}/README.md)\n" for title in topics)
    _overview_roadmap(project, "## Topics\n\n" + links, topics)
    out = tmp_path / "out"

    render_site(project / "blueprint", out, lean_root=project)

    assert _overview_mark(out / "wiki/README.md") == (True, ["Roadmap"], ["Roadmap"])


_OVERVIEW = "# Chapter\n\n## Topics\n\n- [Topic A](a/README.md)\n- [Topic B](b/README.md)\n"


def _overview_rows() -> dict[str, dict[str, object]]:
    """Index rows for roadmap/chapter/README.md: the topic Chapter, its child topics Topic A and Topic B, Topic C
    under the collection Group, and Topic A's own child Deep."""
    def row(node_id: str, title: str, parent: str | None, **fields: object) -> dict[str, object]:
        place = "roadmap" if node_id == "roadmap" else f"roadmap/{node_id}"
        return {"kind": "scope", "title": title, "result": False, "scope": node_id, "parent": parent,
                "navigation": None, "route": f"../{place}/index.html", **fields}

    return {
        "roadmap": row("roadmap", "Library", None),
        "chapter": row("chapter", "Chapter", "roadmap"),
        "chapter/a": row("chapter/a", "Topic A", "chapter"),
        "chapter/b": row("chapter/b", "Topic B", "chapter"),
        "chapter/group": row("chapter/group", "Group", "chapter", navigation="collection"),
        "chapter/group/c": row("chapter/group/c", "Topic C", "chapter/group"),
        "chapter/a/deep": row("chapter/a/deep", "Deep", "chapter/a"),
        "chapter/note": row("chapter/note", "Note", "chapter", kind="node", scope="chapter",
                            route="../roadmap/chapter/index.html#note"),
    }


@pytest.mark.parametrize(("text", "change", "expected"), [
    pytest.param(_OVERVIEW, {}, True, id="overview"),
    pytest.param(_OVERVIEW.replace("- [Topic A](a/README.md)\n- [Topic B](b/README.md)",
                                   "1. [Topic A](a/README.md)\n\n2. [Topic B](b/README.md)"), {}, True, id="loose_ordered_list"),
    pytest.param(_OVERVIEW + "- [Topic C](group/c/README.md)\n", {}, True, id="through_a_collection"),
    pytest.param(_OVERVIEW + "\n## More\n\n- [Topic C](group/c/README.md)\n", {}, True, id="two_sections"),
    pytest.param(_OVERVIEW + "\n<!-- An authored note. -->\n\n<style>p { margin: 0; }</style>\n", {}, True,
                 id="what_the_reader_removes"),
    pytest.param(_OVERVIEW.replace("## Topics", "The scalar is nonzero.\n\n## Topics"), {}, False, id="prose"),
    pytest.param(_OVERVIEW + "\n<p hidden>Hidden authored mathematics.</p>\n", {}, False, id="hidden_prose"),
    pytest.param(_OVERVIEW + '\n<div hidden class="bp-reading-overview"></div>\n', {}, False, id="untrusted_hidden"),
    pytest.param(_OVERVIEW.replace("# Chapter", "<h1 hidden>Chapter</h1>"), {}, False, id="hidden_title"),
    pytest.param(_OVERVIEW.replace("# Chapter", "# Chapter {: .lead }"), {}, False, id="title_attributes"),
    pytest.param(_OVERVIEW.replace("# Chapter", "# Chapter $x=0$"), {"chapter": {"title": "Chapter $x=0$"}}, False,
                 id="math_title"),
    pytest.param(_OVERVIEW.replace("## Topics", "## Sources"), {}, False, id="sources"),
    pytest.param(_OVERVIEW.replace("## Topics", "## Proof depends on"), {}, False, id="proof"),
    pytest.param(_OVERVIEW.replace("## Topics", "## Notation\n\n### Topics"), {}, False, id="under_notation"),
    pytest.param(_OVERVIEW.replace("## Topics", "## Topics $x$"), {}, False, id="math_heading"),
    # A title with a section's anchor makes every section under it one, as the book read it.
    pytest.param(_OVERVIEW.replace("# Chapter", "# Notation"), {"chapter": {"title": "Notation"}}, False,
                 id="notation_title"),
    pytest.param(_OVERVIEW + '\n<ul hidden><li><a href="group/c/index.html">Topic C</a></li></ul>\n', {}, False,
                 id="hidden_list"),
    pytest.param(_OVERVIEW.replace("(a/README.md)", "(a/README.md), with an explanation"), {}, False, id="mixed_list"),
    pytest.param(_OVERVIEW.replace("(b/README.md)", "(b/README.md) $x$"), {}, False, id="list_math"),
    pytest.param(_OVERVIEW + "\n```\ntheorem exact_statement\n```\n", {}, False, id="code"),
    pytest.param(_OVERVIEW + "\n<cite>Original reference</cite>\n", {}, False, id="citation"),
    pytest.param(_OVERVIEW.replace("b/README.md", "b/README.md#retained-formula"), {}, False, id="section_link"),
    pytest.param(_OVERVIEW.replace("b/README.md", "b/README.md?edition=1"), {}, False, id="query"),
    pytest.param(_OVERVIEW.replace("b/README.md", "b/README.md#/../index.html"), {}, False, id="section_with_dot_segments"),
    pytest.param(_OVERVIEW.replace("b/README.md", "b/README.md?/../index.html"), {}, False, id="query_with_dot_segments"),
    # Trimmed as the book trims a link's words: JavaScript takes off U+FEFF too.
    pytest.param(_OVERVIEW.replace("[Topic B]", "[Topic B\ufeff]"), {}, True, id="trimmed_as_the_book_trims"),
    pytest.param(_OVERVIEW.replace("b/README.md", "https://outside.test/b.html"), {}, False, id="outside_link"),
    # Even where its dot segments would cancel the scheme and the host, as a path.
    pytest.param(_OVERVIEW.replace("b/README.md", "https://outside.test/../../b/index.html"), {}, False,
                 id="outside_link_with_dot_segments"),
    pytest.param(_OVERVIEW.replace("b/README.md", "mailto:x/../b/index.html"), {}, False, id="scheme_with_dot_segments"),
    pytest.param(_OVERVIEW.replace("b/README.md", "http://[b/index.html"), {}, False, id="unparsable_link"),
    pytest.param(_OVERVIEW + "\n## Authored section\n", {}, False, id="unknown_heading"),
    pytest.param("# Chapter\n\n- [Topic A](a/README.md)\n- [Topic B](b/README.md)\n", {}, False, id="untitled_list"),
    pytest.param(_OVERVIEW + "- [Deep](a/deep/README.md)\n", {}, False, id="grandchild"),
    pytest.param(_OVERVIEW + "- [Note](README.md#note)\n", {}, False, id="statement_link"),
    pytest.param(_OVERVIEW.replace("[Topic B]", "[Topic Bee]"), {}, False, id="renamed_link"),
    pytest.param(_OVERVIEW, {"chapter/b": {"navigation": "source"}}, False, id="source_child"),
    pytest.param(_OVERVIEW, {"chapter/b": {"kind": "node", "scope": "chapter"}}, False, id="leaf_child"),
    pytest.param(_OVERVIEW, {"chapter/b": {"parent": None}}, False, id="orphan_child"),
    # The reader's route map keeps the last row with a route, as this one does.
    pytest.param(_OVERVIEW, {"chapter/b-copy": {"kind": "node", "title": "Topic B", "result": True, "scope": "chapter",
                                                 "parent": "chapter", "route": "../roadmap/chapter/b/index.html"}},
                 False, id="route_taken_by_a_later_row"),
    pytest.param(_OVERVIEW, {"chapter": {"navigation": "source"}}, False, id="source_owner"),
    pytest.param(_OVERVIEW, {"chapter": {"result": True}}, False, id="result_owner"),
    pytest.param(_OVERVIEW, {"chapter": {"scope": None}}, False, id="no_scope_owner"),
    pytest.param(_OVERVIEW, {"chapter": {"kind": "node"}}, False, id="owner_kind_node"),
    pytest.param(_OVERVIEW, {"chapter": {"navigation": "collection"}}, False, id="owner_collection"),
    pytest.param(_OVERVIEW, {"chapter/b": {"kind": "node"}}, False, id="child_kind_node"),
    pytest.param(_OVERVIEW, {"chapter/b": {"navigation": "transparent"}}, False, id="child_transparent"),
    # The title is the row's, which a page's frontmatter can make differ from its H1.
    pytest.param(_OVERVIEW, {"chapter": {"title": "Library chapter"}}, False, id="other_title"),
    pytest.param("# Chapter\n", {}, True, id="only_h1"),
    pytest.param("## Chapter\n", {}, False, id="only_h2"),
    pytest.param(_OVERVIEW.replace("# Chapter", "# <span>Chapter</span>"), {}, False, id="h1_with_element"),
    pytest.param(_OVERVIEW.replace("# Chapter", "# *Chapter*"), {}, False, id="emphasized_title"),
    pytest.param(_OVERVIEW.replace("# Chapter", "# Statement"), {"chapter": {"title": "Statement"}}, False,
                 id="statement_title"),
    pytest.param("# Chapter\n\n<!-- c --> words\n\n## Topics\n\n- [Topic A](a/README.md)\n- [Topic B](b/README.md)\n",
                 {}, False, id="top_text"),
    pytest.param(_OVERVIEW.replace("## Topics", "<h2 hidden>Topics</h2>"), {}, False, id="hidden_heading"),
    pytest.param(_OVERVIEW.replace("## Topics", "## Topics `x`"), {}, False, id="heading_code"),
    pytest.param(_OVERVIEW.replace("## Topics", "## Topics {: .footnote }"), {}, False, id="heading_footnote_class"),
    pytest.param(_OVERVIEW.replace("## Topics", "## Topics {: role=doc-endnotes }"), {}, False, id="heading_role"),
    pytest.param(_OVERVIEW.replace("## Topics", "## References"), {}, False, id="references_heading"),
    pytest.param(_OVERVIEW.replace("## Topics", "## Bibliography"), {}, False, id="bibliography_heading"),
    pytest.param(_OVERVIEW.replace("## Topics", "## Depends on"), {}, False, id="depends_on_heading"),
    pytest.param(_OVERVIEW.replace("[Topic B]", "[`Topic B`]"), {}, False, id="link_code"),
    pytest.param(_OVERVIEW.replace("[Topic B]", "[Topic <sup>B</sup>]"), {}, False, id="link_sup"),
    pytest.param(_OVERVIEW + "\n## More\n\n<ul></ul>\n", {}, False, id="empty_list"),
    # A child's path is read as the browser reads it, with its percent-encoding undone.
    *(pytest.param(_OVERVIEW + f"- [Topic D]({written})\n",
                   {"chapter/d": {"kind": "scope", "title": "Topic D", "result": False, "scope": "chapter/d",
                                  "parent": "chapter", "navigation": None,
                                  "route": f"../roadmap/chapter/{route}/index.html"}},
                   True, id=name)
      for name, written, route in [("space_path", "<d d/README.md>", "d%20d"),
                                   ("accented_path", "café/README.md", "caf%C3%A9")]),
    # Each title as written and as the page shows it: Markdown reads \[ as an escaped bracket.
    *(pytest.param(_OVERVIEW.replace("# Chapter", "# " + written), {"chapter": {"title": shown}}, False,
                   id=f"tex_title_{n}")
      for n, (written, shown) in enumerate(
          [("$x=0$", "$x=0$"), (r"\(x=0\)", r"\(x=0\)"), (r"\\[x=0\\]", r"\[x=0\]"), (r"\RR", r"\RR")])),
    *(pytest.param(_OVERVIEW.replace("## Topics", "## " + heading), {}, False, id=f"tex_heading_{n}")
      for n, heading in enumerate([r"\RR", "$x=0", r"\(x=0\)", r"\\[x=0\\]", "Study $x$", r"\begin{matrix}", r"\$"])),
])
def test_the_overview_mark_reads_the_reading_as_the_book_did(
    tmp_path: Path, text: str, change: dict[str, dict[str, object]], expected: bool,
) -> None:
    """The cases the book's readerIsOverview was tested on, and more its code decides the same way, now that render
    decides: authored mathematics, sources, proofs, notation, formulas, code, a title that is not the topic's as
    plain text, links that are not to a direct child topic, and an owner that is not a topic all keep a page read."""
    rows = _overview_rows()
    for node_id, fields in change.items():
        rows[node_id] = {**rows.get(node_id, {}), **fields}
    page = tmp_path / "roadmap/chapter/README.md"
    assert render_module._reader_marks(
        "---\ntitle: Chapter\n---\n" + text, page=page, destination=tmp_path, owner="chapter", scope="chapter",
        records=rows, routes=render_module._overview_routes(rows),
    )[1] is expected
    # A page's reading is an overview only of the topic its route shows.
    assert render_module._reader_marks(
        text, page=page, destination=tmp_path, owner="chapter", scope="roadmap", records=rows,
        routes=render_module._overview_routes(rows),
    ) == ((), False)


_SECTION = _OVERVIEW.split("\n", 2)[2]


def test_the_frames_rule_takes_any_id_and_each_list_under_it() -> None:
    """The frame hides a child index by its heading's ID, written as a CSS string, so a quote, a backslash or a line
    break in it ends nothing, and by each list under it. Render publishes heading IDs as slugs and the site's Markdown
    merges lists that stand side by side, so a published page holds neither, but the rule takes them."""
    frame = dag_viewer.render_boot(style_href="style.css", indexes=[('again"\\é\n<', 2), ("notes", 1)])
    again = '.bp-book-frame [id="again\\22 \\5c é\\a \\3c "]'
    assert re.findall(r"<style>(.*?)</style>", frame) == [", ".join([
        again, again + " + :is(ul, ol)", again + " + :is(ul, ol) + :is(ul, ol)",
        '.bp-book-frame [id="notes"]', '.bp-book-frame [id="notes"] + :is(ul, ol)',
    ]) + " { display: none !important; }"]
    assert "<style>" not in dag_viewer.render_boot(style_href="style.css")


@pytest.mark.parametrize(("text", "change", "expected"), [
    pytest.param(_OVERVIEW, {}, (("topics", 1),), id="index"),
    # Prose elsewhere makes the page no overview, but leaves its index one.
    pytest.param(_OVERVIEW.replace("## Topics", "The scalar is nonzero.\n\n## Topics"), {}, (("topics", 1),),
                 id="beside_prose"),
    pytest.param(_OVERVIEW + "\n## More\n\n- [Topic C](group/c/README.md)\n", {}, (("topics", 1), ("more", 1)),
                 id="two_sections"),
    # Lists side by side, as the converter writes them where something stands between them.
    pytest.param(_OVERVIEW + "\n<!-- The next list. -->\n\n- [Topic C](group/c/README.md)\n", {}, (("topics", 2),),
                 id="two_lists"),
    pytest.param("# Chapter\n\n## Topics\n\n<ul><li><a href=\"a/index.html\">Topic A</a></li></ul>\n", {},
                 (("topics", 1),), id="html_list"),
    pytest.param("# Chapter\n\n## Topics\n\n<ul><li><p><a href=\"a/index.html\">Topic A</a></p></li></ul>\n", {},
                 (("topics", 1),), id="loose_html_list"),
    pytest.param(_OVERVIEW.replace("- [Topic A](a/README.md)\n- [Topic B](b/README.md)",
                                   "1. [Topic A](a/README.md)\n2. [Topic B](b/README.md)"), {}, (("topics", 1),),
                 id="ordered_list"),
    # A heading in HTML, as render writes a page that holds a <, gets its ID where MkDocs publishes the page.
    pytest.param(_OVERVIEW.replace("## Topics", "<h2>Topics</h2>"), {}, (("topics", 1),), id="html_heading"),
    # At any depth, as the book's reader looked, though not inside a proof.
    pytest.param(f'# Chapter\n\n<div markdown="1">\n\n{_SECTION}\n</div>\n', {}, (("topics", 1),), id="nested"),
    pytest.param("# Chapter\n\n" + "".join(f"> {line}".rstrip() + "\n" for line in _SECTION.splitlines()), {},
                 (("topics", 1),), id="quoted"),
    pytest.param(f'# Chapter\n\n<div class="bp-proof" markdown="1">\n\n{_SECTION}\n</div>\n', {}, (),
                 id="in_a_proof"),
    pytest.param(_OVERVIEW.replace("## Topics", "## Topics\n\nThe topics, in order."), {}, (), id="section_prose"),
    pytest.param(_OVERVIEW.replace("(a/README.md)", "(a/README.md), with an explanation"), {}, (), id="mixed_list"),
    pytest.param(_OVERVIEW.replace("## Topics", "## Sources"), {}, (), id="sources"),
    pytest.param(_OVERVIEW.replace("# Chapter", "# Chapter $x=0$"), {"chapter": {"title": "Chapter $x=0$"}}, (),
                 id="math_title"),
    pytest.param(_OVERVIEW + "- [Deep](a/deep/README.md)\n", {}, (), id="grandchild"),
    pytest.param(_OVERVIEW, {"chapter/b": {"navigation": "source"}}, (), id="source_child"),
    # A heading is named by its ID: one another element shares, or one with a space, stays shown.
    pytest.param(_OVERVIEW.replace("## Topics", '<h2 id="topics">Topics</h2>')
                 + '\n## Notes\n\n<p id="topics">An authored anchor.</p>\n', {}, (), id="shared_id"),
    pytest.param(_OVERVIEW.replace("## Topics", '<h2 id="our topics">Topics</h2>'), {}, (), id="spaced_id"),
])
def test_child_indexes_are_the_sections_the_books_reader_hid(
    tmp_path: Path, text: str, change: dict[str, dict[str, object]], expected: tuple[tuple[str, int], ...],
) -> None:
    """A child index is a section that only lists the topic's child topics, as the book's reader found one once its
    index arrived, now that render finds them for the frame and the book: at any depth, outside sources, proofs and
    notation. Render names each by its heading's ID with the number of lists under it, on a page that holds a
    statement too."""
    rows = _overview_rows()
    for node_id, fields in change.items():
        rows[node_id] = {**rows.get(node_id, {}), **fields}
    for statements in (False, True):
        marks, _ = render_module._reader_marks(
            text, page=tmp_path / "roadmap/chapter/README.md", destination=tmp_path, owner="chapter", scope="chapter",
            records=rows, routes=render_module._overview_routes(rows), statements=statements,
        )
        assert marks == expected


def test_a_child_index_is_found_on_a_page_render_wrote_as_html(tmp_path: Path) -> None:
    """A page that holds a < anywhere, in a formula or an autolink, reaches MkDocs as the HTML render wrote for it,
    with headings that get their IDs only inside the page's markdown="1" blocks. Render reads the page there, so its
    child index is found as on any other page."""
    rows = _overview_rows()
    for opening in ("For $n < 5$, things.", "See <https://example.org>."):
        text = render_module._protect_narrative_markdown(
            _OVERVIEW.replace("## Topics", f"{opening}\n\n## Topics") + "\n## Notes\n\nText.\n"
        )
        assert "<h2>Topics</h2>" in text
        for statements in (False, True):
            assert render_module._reader_marks(
                text, page=tmp_path / "roadmap/chapter/README.md", destination=tmp_path, owner="chapter",
                scope="chapter", records=rows, routes=render_module._overview_routes(rows), statements=statements,
            ) == ((("topics", 1),), False)


def test_a_topics_child_index_is_hidden_in_its_frame_and_named_for_the_book(tmp_path: Path) -> None:
    """On a topic's page, and on one that holds statements too, each child index's heading is named on the reading
    for the book, and the frame hides it with the lists under it from the first paint. A page without one carries
    neither."""
    project = _project(tmp_path)
    _overview_roadmap(project, "Two subjects.\n\n## Topics\n\n- [Algebra](algebra/README.md)\n"
                               "- [Topology](topology/README.md)\n")
    algebra = project / "blueprint/roadmap/algebra"
    _edit(algebra / "README.md", "- [Lemma](lemma.md)\n",
          "- [Lemma](lemma.md)\n\n## Subtopics\n\n- [Groups](groups/README.md)\n")
    (algebra / "groups").mkdir()
    (algebra / "groups/README.md").write_text("# Groups\n\n- [Order](order.md)\n", encoding="utf-8")
    write_annotated(algebra / "groups/order.md", "---\ndeclaration: lemma\n---\n\n# Order\n\nAn order.\n")
    out = tmp_path / "out"

    render_site(project / "blueprint", out, lean_root=project)

    def marks(page: Path) -> tuple[str | None, list[str]]:
        text = page.read_text(encoding="utf-8")
        (source,) = re.findall(r'<div class="bp-reading-source"[^>]*>', text)
        named = re.search(r' data-reader-indexes="([^"]*)"', source)
        frame = text[text.index('<div class="bp-dag-viewer bp-dag-integrated bp-book-frame"'):text.index("<header")]
        return named and named.group(1), re.findall(r"<style>(.*?)</style>", frame)

    rule = '.bp-book-frame [id="{0}"], .bp-book-frame [id="{0}"] + :is(ul, ol) {{ display: none !important; }}'
    assert marks(out / "wiki/README.md") == ("topics", [rule.format("topics")])
    assert marks(out / "wiki/algebra/README.md") == ("subtopics", [rule.format("subtopics")])
    assert marks(out / "wiki/topology/README.md") == (None, [])


@pytest.mark.parametrize(
    ("title", "caption", "shown"),
    [
        ("Theorem (Crystallographic Restriction)", "Theorem", "Crystallographic Restriction"),
        ("theorem (Lagrange)", "Theorem", "Lagrange"),
        ("Theorem", "Theorem", ""),
        ("THEOREM", "Theorem", ""),
        ("Theorem ()", "Theorem", ""),
        # Nested parentheses: only the outer pair goes.
        ("Theorem (Lagrange (finite groups))", "Theorem", "Lagrange (finite groups)"),
        ("Theorem (Sylow (p) (q))", "Theorem", "Sylow (p) (q)"),
        # The outer parentheses do not enclose the rest, so the title stays.
        ("Theorem (A) and (B)", "Theorem", "Theorem (A) and (B)"),
        ("Theorem (open (paren)", "Theorem", "Theorem (open (paren)"),
        # Another kind, a bare word or no parentheses: nothing to strip.
        ("Lemma (Zorn)", "Theorem", "Lemma (Zorn)"),
        ("Theorem of Lagrange", "Theorem", "Theorem of Lagrange"),
        ("Theorems (plural)", "Theorem", "Theorems (plural)"),
        ("Top", "Theorem", "Top"),
        ("Section (Finite subgroups)", "Definition", "Section (Finite subgroups)"),
    ],
)
def test_display_title_drops_a_kind_the_caption_already_shows(title: str, caption: str, shown: str) -> None:
    assert _display_title(title, caption) == shown


def test_statement_headings_and_references_do_not_repeat_the_kind(tmp_path: Path) -> None:
    project = _project(tmp_path)
    roadmap = project / "blueprint" / "roadmap"
    titles = {"base": "Definition", "top": "Theorem (Top (finite case))"}
    for node_id, title in titles.items():
        path = roadmap / f"{node_id}.md"
        authored = path.read_text(encoding="utf-8")
        path.write_text(authored.replace(f"# {node_id.capitalize()}\n", f"# {title}\n"), encoding="utf-8")
    render_site(project / "blueprint", tmp_path / "out", lean_root=project, repository_url="", ref="")
    page = (tmp_path / "out/wiki/README.md").read_text(encoding="utf-8")
    base, top = page[page.index('id="base"') : page.index('id="top"')], page[page.index('id="top"') :]

    # A title that is only the kind word is the name, shown once with no kind above it.
    assert "bp-thmcaption" not in base
    assert '<span class="bp-thmtitle">Definition</span>' in base
    assert (
        '<span class="bp-thmcaption" data-search-exclude>Theorem</span><span class="bp-thmtitle">Top (finite case)</span>'
    ) in top
    assert 'href="#top">Top (finite case)</a>' in base
    assert 'href="#base">Definition</a>' in top
    # The graph keeps the authored titles.
    chapter = json.loads((tmp_path / "out/dependencies/chapters/roadmap.json").read_text(encoding="utf-8"))
    assert {node["id"]: node["title"] for node in chapter["nodes"]} == titles


def _cards(page: str) -> dict[str, dict[str, object]]:
    """Each statement card on a page render wrote, as the site publishes it: its heading's caption, its title's HTML
    and its "#" link's name, and the text of each reference link in it, by the node or anchor named."""

    def inner(element: object) -> str:
        return (element.text or "") + "".join(
            ElementTree.tostring(child, encoding="unicode", method="html") for child in element
        )

    tree = html5lib.parse(site_converter().convert(get_data(page)[0]), treebuilder="etree", namespaceHTMLElements=False)
    cards = {}
    for card in tree.iter("div"):
        if "bp-thmwrapper" not in (card.get("class") or "").split():
            continue
        [heading] = [element for element in card.iter("h4") if "bp-thmheading" in element.get("class", "")]
        spans = {span.get("class"): span for span in heading.iter("span")}
        [permalink] = [link for link in heading.iter("a") if link.get("aria-label")]
        cards[heading.get("id")] = {
            "caption": inner(spans["bp-thmcaption"]) if "bp-thmcaption" in spans else None,
            "title": inner(spans["bp-thmtitle"]),
            "label": permalink.get("aria-label"),
            "links": {
                link.get("href").removeprefix("#"): inner(link)
                for link in card.iter("a")
                if "bp-ref" in (link.get("class") or "").split()
            },
        }
    return cards


def test_a_title_is_typeset_escaped_and_read_as_its_page_reads_it() -> None:
    """A title's TeX showed as typed, dollar signs and all, everywhere but the reader's references, and a card's
    title sits in raw HTML, which keeps a Markdown escape as typed (#727)."""
    typeset = 'Top on <span class="arithmatex">\\(\\mathbb{R}^n\\)</span>'
    assert titles_module._title_html("Top on $\\mathbb{R}^n$") == render_module._label_html("Top on $\\mathbb{R}^n$") == typeset
    assert titles_module._title_html("Plain <b>title</b>") == "Plain &lt;b&gt;title&lt;/b&gt;"
    assert titles_module._title_html(r"foo\_bar") == render_module._label_html(r"foo\_bar") == "foo_bar"
    assert titles_module._title_html(r"1. Intro to a\_b {#intro}") == "1. Intro to a_b"
    # Code keeps its own reading, backslash and all.
    assert titles_module._title_html(r"`code\_x` and a\_b") == "<code>code\\_x</code> and a_b"
    assert titles_module._plain_title(r"\#1") == "#1"


#: Statement titles as authored, with the title and the "#" link's name their card shows (None where any title
#: will do). The link's name reads a title as the explorer's tab does: each formula as text, code as typed, and
#: the statement's kind when the title reads as nothing.
_TITLES = {
    "numbered": ("Theorem 7.7 (Bézout)", "Theorem 7.7 (Bézout)", "Theorem 7.7 (Bézout)"),
    "math": ("Top on $\\mathbb{R}^n$", 'Top on <span class="arithmatex">\\(\\mathbb{R}^n\\)</span>', "Top on ℝⁿ"),
    "formula_and_code": ("Top on $\\mathbb{R}^n$ and `$x$`", None, "Top on ℝⁿ and $x$"),
    "code": ("The `foo` lemma", None, "The `foo` lemma"),
    "reads_empty": ("$\\,$", None, "Theorem"),
    "reads_blank": ("$\\,$ $\\,$", None, "Theorem"),
    "trims_spaces": ("$\\,$ Top $\\,$", None, "Top"),
    "escaped": ("Top foo\\_bar", "Top foo_bar", "Top foo_bar"),
}


def test_a_statements_title_reads_the_same_in_its_heading_and_its_links(tmp_path: Path) -> None:
    """A source's own numbering stays in the heading and its links: only the generated counter went. An H1 of only
    whitespace loads an empty title, and without a number the heading and links would show nothing, so the kind
    names it. TeX is typeset and an escape read (#727), on the card and in its "#" link's name."""
    project = _project(tmp_path)
    roadmap = project / "blueprint/roadmap"
    _edit(roadmap / "base.md", "# Base\n", "# \t\n")
    for stem, (title, _shown, _label) in _TITLES.items():
        write_annotated(
            roadmap / f"{stem}.md", f"---\ndeclaration: theorem\n---\n\n# {title}\n\n## Depends on\n\n- [Base](base.md)\n"
        )
    render_site(project / "blueprint", tmp_path / "out", lean_root=project, repository_url="", ref="")
    cards = _cards((tmp_path / "out/wiki/README.md").read_text(encoding="utf-8"))

    assert (cards["base"]["caption"], cards["base"]["title"]) == (None, "Definition")
    assert cards["base"]["label"] == "Link to Definition" and cards["top"]["links"]["base"] == "Definition"
    assert (cards["numbered"]["caption"], cards["base"]["links"]["numbered"]) == ("Theorem", "Theorem 7.7 (Bézout)")
    for stem, (_title, shown, label) in _TITLES.items():
        assert cards[stem]["label"] == f"Link to {label}", stem
        assert shown is None or cards[stem]["title"] == shown, stem


def test_a_permalink_name_without_the_index_parts_reads_only_delimited_formulas() -> None:
    """The search index gives no parts for a title with a link, and the explorer then reads only formulas in \\( \\),
    so a literal $ stays. The "#" link's name does the same."""
    assert titles_module._plain_title("Top on \\(\\mathbb{R}^n\\) via [x](y)") == "Top on ℝⁿ via [x](y)"
    assert titles_module._plain_title("Costs $5 via [x](y)") == "Costs $5 via [x](y)"


@pytest.mark.parametrize(
    ("authored", "shown"),
    [
        (
            "Groups $\\mathbb{Z}/n$ and code `$literal$`",
            'Groups <span class="arithmatex">\\(\\mathbb{Z}/n\\)</span> and code <code>$literal$</code>',
        ),
        # A title with no math or code is shown as its page's heading shows it, without its asterisks.
        ("The *p*-adic numbers", "The p-adic numbers"),
    ],
    ids=["math-and-code", "emphasis"],
)
def test_next_up_names_a_chapter_as_its_page_heading_shows_it(tmp_path: Path, authored: str, shown: str) -> None:
    """A chapter page's header holds its title's visible text, so converting that read a code `$literal$` as math."""
    project = _project(tmp_path)
    folder = project / "blueprint/roadmap/chapter"
    folder.mkdir()
    (folder / "README.md").write_text(f"# {authored}\n\n- [Deep](deep.md)\n", encoding="utf-8")
    write_annotated(folder / "deep.md", "---\ndeclaration: theorem\n---\n\n# Deep\n\nA result still to state.\n")
    out = tmp_path / "out"

    render_site(project / "blueprint", out, lean_root=project)

    assert f'<a href="wiki/chapter/index.html">{shown}</a>' in (out / "README.md").read_text(encoding="utf-8")
    assert not any("\\(literal\\)" in page.read_text(encoding="utf-8") for page in out.rglob("*.md"))


def test_a_caption_names_the_command_after_its_modifiers_or_reads_node() -> None:
    def caption(declaration: str | None) -> str:
        return site_index._declaration_label(SimpleNamespace(catalog=None, declaration=declaration))

    assert [caption(word) for word in ("irreducible_def", "public def", "noncomputable  Opaque", "functor", None)] == [
        "Definition", "Definition", "Definition", "Functor", "Node"
    ]


def test_a_declaration_with_no_caption_reads_as_written(tmp_path: Path) -> None:
    """Issue #485: 111 Hartshorne articles read "Node N". Modifiers before a known command drop."""
    project = _project(tmp_path)
    roadmap = project / "blueprint" / "roadmap"
    for node_id, before, after in (("base", "def", "noncomputable def"), ("top", "theorem", "short exact sequence")):
        edit_annotated(roadmap / f"{node_id}.md", f"declaration: {before}\n", f"declaration: {after}\n")
    render_site(project / "blueprint", tmp_path / "out", lean_root=project, repository_url="", ref="")
    page = (tmp_path / "out/wiki/README.md").read_text(encoding="utf-8")

    assert '<span class="bp-thmcaption" data-search-exclude>Definition</span>' in page
    assert '<span class="bp-thmcaption" data-search-exclude>Short exact sequence</span>' in page
    assert 'href="#top">Top</a>' in page


def test_a_chapter_places_statements_in_the_authored_narrative(tmp_path: Path) -> None:
    _render(tmp_path)
    page = (tmp_path / "out/wiki/README.md").read_text(encoding="utf-8")

    assert page.index("This chapter develops") < page.index('class="bp-progress-overview"')
    assert page.index("## Definitions") < page.index('id="base"') < page.index("## Results")
    assert page.index("## Results") < page.index('id="top"')
    assert '<div class="bp-thmwrapper theorem-style-definition bp-fully_proved" data-autoform-node-id="base"' in page
    assert '<div class="bp-thmwrapper theorem-style-plain bp-fully_proved" data-autoform-node-id="top"' in page
    # The anchor is on the card's heading, so site search gives the card a record of its own.
    assert '<h4 class="bp-thmheading" id="base">' in page
    assert '<h4 class="bp-thmheading" id="top">' in page
    assert '<div class="bp-search-names" hidden>Project.Base</div>' in page
    assert '<div class="bp-search-names" hidden>Project.top</div>' in page
    assert 'data-autoform-node-id="base"' in page
    assert 'data-autoform-node-id="top"' in page
    # A statement is headed by its name, with its kind above it and no generated number.
    assert (
        '<span class="bp-thmcaption" data-search-exclude>Definition</span>'
        '<span class="bp-thmtitle">Base</span>'
    ) in page
    # The permalink keeps its accessible name while search excludes its punctuation.
    assert '<a class="bp-permalink" href="#base" aria-label="Link to Base" data-search-exclude>#</a>' in page
    assert '<span class="bp-thmtitle">Top</span>' in page
    assert "The main result." in page
    assert "<strong>2</strong> fully proved" in page
    assert f'<span class="bp-progress-state" title="{html.escape(MEANINGS["fully_proved"])}">' in page
    # A node's own subheadings must not compete with the chapter's structure,
    # and a notes heading starts no search record of its own.
    assert '<h6 data-search-exclude="1" markdown="1">Sources</h6>' in page
    assert "\n## Sources" not in page
    assert "## Depends on" not in page
    assert "Other statements" not in page


def test_a_one_statement_chapter_leaves_its_status_to_the_card(tmp_path: Path) -> None:
    project = _project(tmp_path)
    roadmap = project / "blueprint/roadmap"
    (roadmap / "base.md").unlink()
    readme, top = roadmap / "README.md", roadmap / "top.md"
    readme.write_text(readme.read_text(encoding="utf-8").replace("## Definitions\n\n- [Base](base.md)\n\n", ""), encoding="utf-8")
    top.write_text(
        top.read_text(encoding="utf-8").replace("- [Base](base.md)\n", "This node has no prerequisites.\n"),
        encoding="utf-8",
    )

    render_site(project / "blueprint", tmp_path / "out", lean_root=project)
    page = (tmp_path / "out/wiki/README.md").read_text(encoding="utf-8")

    assert 'id="top"' in page
    assert "bp-progress-overview" not in page


def test_inline_triple_backticks_do_not_hide_the_chapter_structure(tmp_path: Path) -> None:
    # Only a line that starts with the backticks can be mistaken for an opening fence.
    project = _project(tmp_path)
    readme = project / "blueprint/roadmap/README.md"
    readme.write_text(
        readme.read_text(encoding="utf-8").replace(
            "This chapter develops",
            "```x``` is inline code here.\n\nThis chapter develops",
        ),
        encoding="utf-8",
    )
    render_site(project / "blueprint", tmp_path / "out", lean_root=project)

    page = (tmp_path / "out/wiki/README.md").read_text(encoding="utf-8")
    assert page.index('class="bp-progress-overview"') < page.index("## Definitions") < page.index('id="base"')
    assert "Other statements" not in page


def test_unplaced_statements_use_an_explicit_fallback_section(tmp_path: Path) -> None:
    project = _project(tmp_path)
    roadmap = project / "blueprint/roadmap"
    (roadmap / "README.md").write_text(
        "# Roadmap\n\nOpening prose.\n\n## Results\n\n- [Top](top.md)\n",
        encoding="utf-8",
    )

    render_site(project / "blueprint", tmp_path / "out", lean_root=project)
    page = (tmp_path / "out/wiki/README.md").read_text(encoding="utf-8")

    assert page.index('id="top"') < page.index("## Other statements")
    assert page.index("## Other statements") < page.index('id="base"')


def test_a_bullet_with_a_bracket_before_its_link_keeps_its_prose(tmp_path: Path) -> None:
    """A link label could reach back to an earlier "[" on its line, so a cited
    or ticked bullet read as a slot and its statement box replaced the line."""
    project = _project(tmp_path)
    (project / "blueprint/roadmap/README.md").write_text(
        "# Roadmap\n\n- [Hartshorne II.3] constructs [Base](base.md)\n- [x] [Top](top.md)\n",
        encoding="utf-8",
    )

    render_site(project / "blueprint", tmp_path / "out", lean_root=project)
    page = (tmp_path / "out/wiki/README.md").read_text(encoding="utf-8")

    assert "- [Hartshorne II.3] constructs [Base](#base)\n- [x] [Top](#top)\n" in page
    assert page.index("## Other statements") < page.index('id="base"')


def test_a_label_holding_half_open_math_is_still_a_link(tmp_path: Path) -> None:
    """The site reads inline math before links, so the "]" in ``$(0,1]$`` does
    not end a label. Check follows such links, but render left the chapter out
    of the book's page order, did not take the bullet as a slot, and left a
    hoisted link pointing where it was filed."""
    project = _project(tmp_path)
    blueprint = project / "blueprint"
    (blueprint / "sources").mkdir()
    (blueprint / "sources/paper.md").write_text("# Paper\n", encoding="utf-8")
    roadmap = blueprint / "roadmap/README.md"
    roadmap.write_text(roadmap.read_text(encoding="utf-8") + "- [On $(0,1]$](ch/README.md)\n", encoding="utf-8")
    chapter = blueprint / "roadmap/ch"
    (chapter / "theorems").mkdir(parents=True)
    (chapter / "README.md").write_text("# Chapter\n\n- [Half-open $(0,1]$](theorems/leaf.md)\n", encoding="utf-8")
    write_annotated(
        chapter / "theorems/leaf.md",
        "---\ndeclaration: lemma\n---\n\n# Leaf\n\nA lemma.\n\n"
        "## Sources\n\n- [Lemma on $(0,1]$](../../../sources/paper.md)\n",
    )

    render_site(blueprint, tmp_path / "out", lean_root=project, repository_url="", ref="")
    page = (tmp_path / "out/wiki/ch/README.md").read_text(encoding="utf-8")

    assert "(wiki/ch/README.md)" in (tmp_path / "out/SUMMARY.md").read_text(encoding="utf-8")
    assert "Other statements" not in page
    assert "- [Lemma on $(0,1]$](../../sources/paper.md)\n" in page


def test_authored_slots_override_dependency_order_for_book_flow(tmp_path: Path) -> None:
    project = _project(tmp_path)
    roadmap = project / "blueprint/roadmap"
    (roadmap / "README.md").write_text(
        "# Roadmap\n\n## Reading order\n\n- [Top](top.md)\n- [Base](base.md)\n",
        encoding="utf-8",
    )

    render_site(project / "blueprint", tmp_path / "out", lean_root=project)
    page = (tmp_path / "out/wiki/README.md").read_text(encoding="utf-8")

    assert page.index('id="top"') < page.index('id="base"')


def test_cross_references_point_at_anchors_on_the_chapter(tmp_path: Path) -> None:
    _render(tmp_path)
    page = (tmp_path / "out/wiki/README.md").read_text(encoding="utf-8")
    ref = json.loads((tmp_path / "out" / PUBLICATION_MANIFEST).read_text(encoding="utf-8"))["git_ref"]

    assert f"https://github.com/owner/repo/blob/{ref}/Project/Basic.lean#L5" in page
    assert '<a class="bp-code-link"' in page
    assert 'aria-label="View Project.top in Lean source"' in page
    assert '<svg class="bp-code-icon"' in page
    assert "bp-context-link" not in page
    assert "Open dependency explorer" not in page
    assert 'data-autoform-node-id="top"' in page and 'id="top"' in page
    assert 'class="bp-reading-source"' in page and 'class="bp-dag-viewer"' in page
    assert '<details class="bp-dependencies"><summary>Uses 1</summary>' in page
    assert '<span class="bp-key">Statement uses</span>' in page
    assert 'href="#base">Base</a>' in page
    assert 'href="#top">Top</a>' in page
    assert 'href="https://github.com/owner/repo/issues/42">#42' in page


def test_a_statement_shows_its_lean_declaration_under_it(tmp_path: Path) -> None:
    """A theorem shows its statement and never its proof; a definition shows whole, its body after `:=` included."""
    project = _project(tmp_path)
    (project / "Project/Basic.lean").write_text(
        "namespace Project\n\n/-- The base. -/\ndef Base : String :=\n  \"a < b\" -- c & d\n\n"
        "theorem top : True := by\n  -- the proof\n  trivial\n\nlemma small : 0 < (fun n : Nat => n) 1 := by\n  decide\n\nend Project\n",
        encoding="utf-8",
    )
    _edit(project / "blueprint/roadmap/top.md", "lean: Project.top\n", "lean: Project.top, Project.small\n")

    render_site(project / "blueprint", tmp_path / "out", lean_root=project)
    page = (tmp_path / "out/wiki/README.md").read_text(encoding="utf-8")

    # Each block follows its statement box, and search leaves it out.
    blocks = re.findall(r'</div>\n\n<div class="bp-lean-source" data-search-exclude="1">\n(.*?)\n</div>', page, re.S)
    # Its strings and comments are marked and escaped, and a lemma, like a theorem, shows no proof.
    assert blocks == [
        '<pre class="bp-lean"><code><span class="bp-lean-keyword">def</span> Base : String :=\n'
        '  <span class="bp-lean-string">&quot;a &lt; b&quot;</span> <span class="bp-lean-comment">-- c &amp; d</span></code></pre>',
        '<pre class="bp-lean"><code><span class="bp-lean-keyword">theorem</span> top : True</code></pre>\n'
        '<pre class="bp-lean"><code><span class="bp-lean-keyword">lemma</span> small : 0 &lt; (<span class="bp-lean-keyword">fun</span> n : Nat =&gt; n) 1</code></pre>',
    ]
    # The keywords are the index's own, Batteries' commands and modifiers included.
    assert lean_blocks_module._lean_code("public theorem_wanted w : True") == (
        '<span class="bp-lean-keyword">public</span> <span class="bp-lean-keyword">theorem_wanted</span> w : True'
    )


def test_a_long_declaration_folds_and_a_statement_shows_three_at_most(tmp_path: Path) -> None:
    project = _project(tmp_path)
    alternatives = "".join(f"  | {n} => {n}\n" for n in range(14))
    theorems = "".join(f"theorem t{n} : True := trivial\n" for n in range(3))
    (project / "Project/Basic.lean").write_text(
        f"namespace Project\n\ndef Base : Nat → Nat\n{alternatives}\ndef Open : Nat → Nat\n{alternatives[alternatives.index('  | 1 '):]}\n"
        f"theorem top : True := trivial\n{theorems}\nend Project\n",
        encoding="utf-8",
    )
    _edit(project / "blueprint/roadmap/base.md", "lean: Project.Base\n", "lean: Project.Base, Project.Open\n")
    # A name with no declaration takes none of the three places.
    _edit(project / "blueprint/roadmap/top.md", "lean: Project.top\n", "lean: Project.missing, Project.top, Project.t0, Project.t1, Project.t2\n")

    render_site(project / "blueprint", tmp_path / "out", lean_root=project)
    page = (tmp_path / "out/wiki/README.md").read_text(encoding="utf-8")

    assert '<details class="bp-lean-fold"><summary><code>Project.Base</code> · 15 lines</summary><pre class="bp-lean">' in page
    # Fourteen lines still show open.
    assert '</details>\n<pre class="bp-lean"><code><span class="bp-lean-keyword">def</span> Open' in page
    top = page.split('data-autoform-node-id="top"', 1)[1].split('<div class="bp-lean-source"', 1)[1].split("</div>", 1)[0]
    assert re.findall(r"theorem</span> (\w+) : True</code>", top) == ["top", "t0", "t1"]


def test_a_catalog_or_an_unread_name_shows_no_lean_declaration(tmp_path: Path) -> None:
    project = _project(tmp_path)
    index = lean_module.index_project(project)
    linker = lean_module.SourceLinker(index, sources={Path("Project/Basic.lean"): (project / "Project/Basic.lean").read_bytes()})

    def blocks(lean: str, catalog: str | None = None, linker: lean_module.SourceLinker = linker) -> list[str]:
        return lean_blocks_module._lean_blocks(SimpleNamespace(catalog=catalog, lean=lean), linker, links={}, formalizing={})

    assert blocks("Project.Base")
    # A catalog can list hundreds of names, so it shows none, as it shows no code icons.
    assert blocks("Project.Base", "module") == []
    assert blocks("Project.Missing") == []
    # Without the captured files there is no text to show.
    assert blocks("Project.Base", linker=lean_module.SourceLinker(index)) == []


def test_a_name_in_a_lean_block_links_its_statement_and_carries_its_card(tmp_path: Path) -> None:
    """A name in a statement's Lean links the statement that formalizes it and carries its declaration's card."""
    project = _project(tmp_path)
    (project / "Project/Basic.lean").write_text(
        "namespace Project\n\ndef Base : Nat := 0\n\ndef e : Nat := 2\n\ndef count : Nat := 3\n\n"
        "def helper (n : Nat) : Nat :=\n  n + Base\n\ntheorem helper_pos : 0 < helper 1 := by\n  simp [helper]\n\n"
        "lemma helper_le : helper 0 ≤ helper 1 := by\n  omega\n\n"
        "def twelve : Nat → Nat\n" + "".join(f"  | {n} => {n}\n" for n in range(10)) + "  | _ => 0\n\n"
        "def thirteen : Nat → Nat\n" + "".join(f"  | {n} => {n}\n" for n in range(11)) + "  | _ => 0\n\n"
        "def long : Nat → Nat\n" + "".join(f"  | {n} => {n}\n" for n in range(13)) + "  | _ => 0\n\n"
        "namespace Inner\ndef twice (x : Nat) : Nat := x + x\nend Inner\n\nopen Inner in\n"
        "theorem top (count : Nat) : twice count = helper e + Base.succ + long 0 := by\n  sorry\n\nend Project\n",
        encoding="utf-8",
    )

    render_site(project / "blueprint", tmp_path / "out", lean_root=project)
    page = (tmp_path / "out/wiki/README.md").read_text(encoding="utf-8")
    top = page.split('data-autoform-node-id="top"', 1)[1].split('<div class="bp-lean-source" data-search-exclude="1">\n', 1)[1]
    code, cards = top.split("</code></pre>", 1)

    # A name a statement formalizes links to it, the part before a field included; one only the sources declare is
    # a name the keyboard can reach. Binders and one-letter names, which may be variables, stay text.
    assert code == (
        '<pre class="bp-lean"><code><span class="bp-lean-keyword">theorem</span> top (count : Nat) : '
        '<span class="bp-lean-ref" tabindex="0" data-lean-name="Project.Inner.twice">twice</span> count = '
        '<span class="bp-lean-ref" tabindex="0" data-lean-name="Project.helper">helper</span> e + '
        '<a class="bp-lean-ref" href="#base" data-lean-name="Project.Base">Base</a>.succ + '
        '<span class="bp-lean-ref" tabindex="0" data-lean-name="Project.long">long</span> 0'
    )
    # Each name's card holds its declaration and file, once, hidden in the block; a long one shows its first lines.
    hidden = cards.split('<div class="bp-lean-names" hidden>\n', 1)[1].split("\n</div>\n</div>", 1)[0]
    entries = dict(re.findall(r'<div data-lean-name="([^"]+)" data-search-exclude="1">(.*?)</div>', hidden, re.S))
    assert list(entries) == ["Project.Inner.twice", "Project.helper", "Project.Base", "Project.long"]
    assert entries["Project.helper"] == (
        '<pre class="bp-lean"><code><span class="bp-lean-keyword">def</span> helper (n : Nat) : Nat :=\n  n + Base</code></pre>'
        '<p class="bp-lean-where">Project/Basic.lean:9</p>'
    )
    assert "  | 10 =&gt; 10\n  ⋯</code>" in entries["Project.long"] and "| 11 " not in entries["Project.long"]

    # A theorem's card shows its statement and never its proof.
    index = lean_module.index_project(project)
    linker = lean_module.SourceLinker(index, sources={Path("Project/Basic.lean"): (project / "Project/Basic.lean").read_bytes()})
    card = lean_blocks_module._lean_card(index.find("Project.helper_pos"), linker)
    assert card is not None and "helper_pos : 0 &lt; helper 1</code>" in card and "simp" not in card
    card = lean_blocks_module._lean_card(index.find("Project.helper_le"), linker)
    assert card is not None and "helper_le : helper 0 ≤ helper 1</code>" in card and "omega" not in card
    # Twelve lines show whole; a thirteenth is cut.
    twelve, thirteen = (lean_blocks_module._lean_card(index.find(f"Project.{n}"), linker) for n in ("twelve", "thirteen"))
    assert twelve is not None and thirteen is not None
    assert "⋯" not in twelve and "  | _ =&gt; 0" in twelve and "  ⋯</code>" in thirteen
    # A link is escaped as an attribute.
    node = SimpleNamespace(catalog=None, lean="Project.top")
    links, formalizing = {"base": 'b?x=1&y="2"'}, {"Project.Base": "base"}
    blocks = lean_blocks_module._lean_blocks(node, linker, links=links, formalizing=formalizing)
    link = '<a class="bp-lean-ref" href="b?x=1&amp;y=&quot;2&quot;" data-lean-name="Project.Base">Base</a>'
    assert link in "\n".join(blocks)


def test_a_private_declaration_whose_name_another_file_shares_links_nothing(tmp_path: Path) -> None:
    """The card, the link and the formalizing statement go by name, which the index files under the public one."""
    project = _project(tmp_path)
    (project / "Project/Other.lean").write_text(
        "namespace Project\n\ntheorem helper : True := trivial\n\nend Project\n", encoding="utf-8"
    )
    (project / "Project/Basic.lean").write_text(
        "namespace Project\n\ndef Base : Nat := 0\n\nprivate def helper : Nat := 1\n\n"
        "theorem top : helper = Base + 1 := rfl\n\nend Project\n",
        encoding="utf-8",
    )

    render_site(project / "blueprint", tmp_path / "out", lean_root=project)
    page = (tmp_path / "out/wiki/README.md").read_text(encoding="utf-8")
    top = page.split('data-autoform-node-id="top"', 1)[1].split("</code></pre>", 1)[0]

    assert 'data-lean-name="Project.Base"' in top and "Project.helper" not in top


def _ilean_place(source: str, written: str, nth: int = 0) -> list[int]:
    """Where the *nth* *written* in *source* lies, as an ``.ilean`` file says: a 0-based line and UTF-16 columns."""
    at = -1
    for _ in range(nth + 1):
        at = source.index(written, at + 1)
    line_start = source.rfind("\n", 0, at) + 1
    column = len(source[line_start:at].encode("utf-16-le")) // 2
    line = source.count("\n", 0, at)
    return [line, column, line, column + len(written.encode("utf-16-le")) // 2]


def _write_ilean(
    build: Path,
    module_name: str,
    source: str,
    usages: list[tuple[str | list[int], int, str, str]],
    definitions: dict[str, str],
    **fields: object,
) -> None:
    """A format-5 ``.ilean`` file for *module_name*: each (written, nth, constant, module) usage, or one at a given
    range, and each defined constant's definition, at its written name. *fields* replace the file's own."""
    references: dict[str, dict[str, object]] = {}

    def entry(constant: str, owner: str) -> dict[str, object]:
        key = json.dumps({"c": {"m": owner, "n": constant}}, separators=(",", ":"))
        return references.setdefault(key, {"definition": None, "usages": []})

    for written, nth, constant, owner in usages:
        place = written if isinstance(written, list) else _ilean_place(source, written, nth)
        entry(constant, owner)["usages"].append([*place, "Project.top"])
    for constant, written in definitions.items():
        entry(constant, module_name)["definition"] = [*_ilean_place(source, written), constant]
    data = {"version": 5, "module": module_name, "directImports": [], "references": references, "decls": {}, **fields}
    path = build.joinpath(*module_name.split(".")).with_suffix(".ilean")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data), encoding="utf-8")


_EXACT_SOURCE = (
    "namespace Project\n\ndef Base : Nat := 0\n\nprivate def helper : Nat := 1\n\nstructure Pt where\n  x : Prop\n\n"
    "theorem top (𝓕 : Filter.{0} Nat) (f : Nat → Nat) (h : 1 ≤ 2) (n : ℕ) : "
    "Tendsto f 𝓕 𝓕 ∧ helper = Base + 1 ∧ Prime 2 ∧\n"
    "    IsIntegral 𝓕 ∧ @id Nat 0 = 0 ∧ Nat.succ_le.mp h ∧ Foo.«bar?&» ∧ Cslib.Thing ∧ "
    "(Pt.mk True).x := sorry\n\n"
    "end Project\n"
)
# The third and fourth "Nat" are the theorem's first two.
_EXACT_USAGES: list[tuple[str | list[int], int, str, str]] = [
    # Lean records a name written with universes twice, with and without them.
    ("Filter.{0}", 0, "Filter", "Mathlib.Order.Filter.Defs"),
    ("Filter", 0, "Filter", "Mathlib.Order.Filter.Defs"),
    ("Nat", 2, "Nat", "Init.Prelude"),
    ("Nat", 3, "Nat", "Init.Prelude"),
    # A usage that ends inside the written name, as a stale file's can, notation, and one past its line's end.
    ("Na", 4, "Na", "Mathlib.Na"),
    ("ℕ", 0, "Nat", "Init.Prelude"),
    ([10, 500, 10, 503], 0, "Nat", "Init.Prelude"),
    ("Tendsto", 0, "Filter.Tendsto", "Mathlib.Order.Filter.Defs"),
    ("helper", 1, "_private.Project.Basic.0.Project.helper", "Project.Basic"),
    ("Base", 1, "Project.Base", "Project.Basic"),
    ("Prime", 0, "Nat.Prime", "Mathlib.Data.Nat.Prime.Defs"),
    ("IsIntegral", 0, "AlgebraicGeometry.IsIntegral", "Mathlib.AlgebraicGeometry.Properties"),
    ("@id", 0, "id", "Init.Prelude"),
    ("Nat.succ_le", 0, "Nat.succ_le", "Init.Data.Nat.Basic"),
    # Dot notation past a constant: Lean records the name after the dot too.
    ("mp", 0, "Iff.mp", "Init.Core"),
    ("Foo.«bar?&»", 0, "Foo.«bar?&»", "Mathlib.Foo"),
    ("Cslib.Thing", 0, "Cslib.Thing", "Cslib.Foundations.Thing"),
    # A constructor, which the project's index does not hold.
    ("Pt.mk", 0, "Project.Pt.mk", "Project.Basic"),
    # The theorem named in its own text, as a recursive call names a definition.
    ("top", 0, "Project.top", "Project.Basic"),
]
_EXACT_DEFINITIONS = {
    "Project.Base": "Base",
    "_private.Project.Basic.0.Project.helper": "helper",
    "Project.Pt": "Pt",
    "Project.top": "top",
}
#: Below a source folder, which the module's name leaves out.
_EXACT_PATH = "src/Project/Basic.lean"


def _exact_project(tmp_path: Path, **fields: object) -> tuple[Path, Path]:
    project = _project(tmp_path)
    (project / "Project/Basic.lean").unlink()
    (project / _EXACT_PATH).parent.mkdir(parents=True)
    (project / _EXACT_PATH).write_text(_EXACT_SOURCE, encoding="utf-8")
    # A project file at a Mathlib module's path is not that module, whose constants still link to the docs.
    mirror = project / "src/Project/Mathlib/Order/Filter/Defs.lean"
    mirror.parent.mkdir(parents=True)
    mirror.write_text("-- The project's own, at a path like Mathlib's.\n", encoding="utf-8")
    build = tmp_path / "build"
    _write_ilean(build, "Project.Basic", _EXACT_SOURCE, _EXACT_USAGES, _EXACT_DEFINITIONS, **fields)
    return project, build


def _top_block(out: Path) -> str:
    """The code of the top statement's Lean block."""
    page = (out / "wiki/README.md").read_text(encoding="utf-8")
    statement = page.split('data-autoform-node-id="top"', 1)[1]
    return statement.split('<pre class="bp-lean"><code>', 1)[1].split("</code></pre>", 1)[0]


def _ilean_notes(report: object) -> list[str]:
    return [warning for warning in report.warnings if ".ilean" in warning]


def test_a_lean_block_links_each_name_to_what_the_build_resolved_it_to(tmp_path: Path) -> None:
    """With the build's ``.ilean`` file, a name links exactly the constant Lean resolved it to, whatever namespace
    or ``open`` it was written under: a project declaration as before, by its full name, a private one too, and a
    constant of a package Mathlib's documentation covers to its page there. Binders, notation, the part of a name
    past its constant, and another package's constants stay text; a project constant the index does not hold is
    looked up as without the file."""
    project, build = _exact_project(tmp_path)

    report = render_site(project / "blueprint", tmp_path / "out", lean_root=project, ileans=build)
    code = _top_block(tmp_path / "out")
    docs = "https://leanprover-community.github.io/mathlib4_docs/find/?pattern="

    def doc(written: str, constant: str, pattern: str | None = None) -> str:
        href = f"{docs}{pattern or constant}#doc"
        return f'<a class="bp-lean-doc" href="{href}" title="{html.escape(constant)}">{written}</a>'

    # Only what the file records links, and only where a usage spans whole components of the name written, past any
    # universes: binders have no usage, the third Nat's ends inside it, and ℕ is notation, not a suffix of Nat.
    assert (
        f"(𝓕 : {doc('Filter', 'Filter')}.{{0}} {doc('Nat', 'Nat')}) (f : {doc('Nat', 'Nat')} → Nat) (h : 1 ≤ 2) "
        f"(n : ℕ) : {doc('Tendsto', 'Filter.Tendsto')} f 𝓕 𝓕 ∧ "
    ) in code
    assert '<span class="bp-lean-ref" tabindex="0" data-lean-name="Project.helper">helper</span> = ' in code
    assert '<a class="bp-lean-ref" href="#base" data-lean-name="Project.Base">Base</a> + 1' in code
    prime, integral = doc("Prime", "Nat.Prime"), doc("IsIntegral", "AlgebraicGeometry.IsIntegral")
    assert f"∧ {prime} 2 ∧\n    {integral} 𝓕" in code
    # A name written after @ links without it; dot notation past a constant stays text.
    assert f"∧ @{doc('id', 'id')} Nat 0 = 0 ∧ {doc('Nat.succ_le', 'Nat.succ_le')}.mp h ∧ " in code
    # The full name is percent-encoded in the link and escaped in its title.
    assert doc("Foo.«bar?&amp;»", "Foo.«bar?&»", "Foo.%C2%ABbar%3F%26%C2%BB") in code
    # Another package's constant stays text, and so does the theorem's own name; the constructor's type links.
    pt = '<span class="bp-lean-ref" tabindex="0" data-lean-name="Project.Pt">Pt</span>'
    assert f"∧ Cslib.Thing ∧ ({pt}.mk True).x" in code
    assert "Project.top" not in code
    # The project's names still carry their cards; the build's data raised no warning.
    assert 'data-lean-name="Project.helper" data-search-exclude="1"' in (tmp_path / "out/wiki/README.md").read_text(
        encoding="utf-8"
    )
    assert not _ilean_notes(report)


def test_render_takes_the_build_by_ileans(tmp_path: Path) -> None:
    project, build = _exact_project(tmp_path)

    argv = ["render", str(project / "blueprint"), "--output", str(tmp_path / "out"), "--lean-root", str(project)]
    assert main([*argv, "--ileans", str(build)]) == 0

    assert "bp-lean-doc" in _top_block(tmp_path / "out")


@pytest.mark.parametrize(
    "problem",
    [
        "no build", "format", "stale", "unrecorded", "inside a longer name", "after a dot", "fewer universes",
        "elsewhere", "missing", "no directory", "unreadable", "unexaminable", "a list", "too large", "other module",
        "another file's module",
    ],
)
def test_without_a_matching_ilean_file_a_lean_block_links_as_before(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, problem: str
) -> None:
    """A file whose ``.ilean`` data is missing, of another format, unreadable, too large, or another module's, and a
    declaration the build no longer records where the file declares it whole (as after an edit since), link names by
    the project's index, as without a build, and render says which."""
    project, build = _exact_project(tmp_path)
    render_site(project / "blueprint", tmp_path / "before", lean_root=project)
    ilean, given = build / "Project/Basic.ilean", build

    def edit(source: str) -> None:
        (project / _EXACT_PATH).write_text(source, encoding="utf-8")
        render_site(project / "blueprint", tmp_path / "before", lean_root=project)

    if problem == "format":
        _write_ilean(build, "Project.Basic", _EXACT_SOURCE, _EXACT_USAGES, _EXACT_DEFINITIONS, version=4)
    elif problem == "stale":
        edit(_EXACT_SOURCE.replace("theorem top", "theorem  top"))
    elif problem == "unrecorded":
        definitions = {name: written for name, written in _EXACT_DEFINITIONS.items() if name != "Project.top"}
        _write_ilean(build, "Project.Basic", _EXACT_SOURCE, _EXACT_USAGES, definitions)
    elif problem == "inside a longer name":
        # The file's place for top now starts a longer name, on the declaration's own attribute line.
        edit(_EXACT_SOURCE.replace("theorem top", "@[simp, top_aux]\ntheorem top"))
    elif problem == "after a dot":
        # And here it ends one.
        edit(_EXACT_SOURCE.replace("theorem top", "@[simpl.top]\ntheorem top"))
    elif problem == "fewer universes":
        # The file records top, a structure, with two universes where the source now writes one and a binder.
        built = _EXACT_SOURCE.replace("theorem top", "structure top.{u, v}")
        _write_ilean(build, "Project.Basic", built, _EXACT_USAGES, {**_EXACT_DEFINITIONS, "Project.top": "top.{u, v}"})
        edit(_EXACT_SOURCE.replace("theorem top", "structure top.{u} (x : Prop)"))
    elif problem == "elsewhere":
        # Another declaration named top stands where the file places this one.
        inner = "namespace Inner\ntheorem top : True := trivial\nend Inner\n"
        edit(_EXACT_SOURCE.replace("  x : Prop\n\n", f"  x : Prop\n{inner}\n"))
    elif problem == "missing":
        ilean.unlink()
    elif problem == "no directory":
        given = tmp_path / "nowhere"
    elif problem == "unreadable":
        ilean.write_text("{", encoding="utf-8")
    elif problem == "unexaminable":
        # As in a build folder that may be listed but not searched: from Python 3.14, is_file() called it missing.
        unexaminable(monkeypatch, ilean)
    elif problem == "a list":
        ilean.write_text("[]", encoding="utf-8")
    elif problem == "too large":
        monkeypatch.setattr(lean_module, "_ILEAN_LIMIT", 1024 * 1024)
        ilean.write_bytes(ilean.read_bytes() + b" " * (1024 * 1024))
    elif problem == "other module":
        _write_ilean(build, "Project.Basic", _EXACT_SOURCE, _EXACT_USAGES, _EXACT_DEFINITIONS, module="Project.Other")
    elif problem == "another file's module":
        ilean.unlink()
        _write_ilean(build, "Basic", _EXACT_SOURCE, _EXACT_USAGES, _EXACT_DEFINITIONS)
        (project / "Basic.lean").write_text("-- The module Basic.\n", encoding="utf-8")

    report = render_site(
        project / "blueprint", tmp_path / "after", lean_root=project, ileans=None if problem == "no build" else given
    )

    assert _top_block(tmp_path / "after") == _top_block(tmp_path / "before")
    assert "bp-lean-doc" not in _top_block(tmp_path / "after")
    file = "src/Project/Basic.lean: its .ilean file"
    missing = (
        "1 Lean file with a Lean block had no .ilean file in the build given, so its names link as without one: "
        "src/Project/Basic.lean"
    )
    stale = (
        f"{file} does not record Project.top where the file declares it, as after an edit since the build, so the Lean "
        "shown for it links as without one"
    )
    unreadable = f"{file} cannot be read, so its Lean blocks link as without one"
    expected = {
        "no build": [],
        "format": [f"{file} is format 4, and render reads format 5, so its Lean blocks link as without one"],
        "stale": [stale],
        "unrecorded": [stale],
        "inside a longer name": [stale],
        "after a dot": [stale],
        "fewer universes": [stale],
        "elsewhere": [stale],
        "missing": [missing],
        "no directory": [
            f"{tmp_path / 'nowhere'} is not a directory, so no .ilean file was read and the names in Lean blocks link "
            "as without a build"
        ],
        "unreadable": [unreadable],
        "unexaminable": [unreadable],
        "a list": [unreadable],
        "too large": [f"{file} is over the 1 MiB render reads, so its Lean blocks link as without one"],
        "other module": [missing],
        "another file's module": [missing],
    }
    assert _ilean_notes(report) == expected[problem]


def test_a_declaration_that_declares_nothing_links_by_its_usages(tmp_path: Path) -> None:
    """A ``proof_wanted`` declares no constant, so the ``.ilean`` file records no definition for its name, and its
    usages alone say what its names mean."""
    project, build = _exact_project(tmp_path)
    wanted = _EXACT_SOURCE.replace("theorem top", "proof_wanted top").replace(" := sorry", "")
    (project / _EXACT_PATH).write_text(wanted, encoding="utf-8")
    definitions = {name: written for name, written in _EXACT_DEFINITIONS.items() if name != "Project.top"}
    _write_ilean(build, "Project.Basic", wanted, _EXACT_USAGES, definitions)

    report = render_site(project / "blueprint", tmp_path / "out", lean_root=project, ileans=build)
    code = _top_block(tmp_path / "out")

    docs = "https://leanprover-community.github.io/mathlib4_docs/find/?pattern="
    assert f'<a class="bp-lean-doc" href="{docs}Filter.Tendsto#doc"' in code
    assert not _ilean_notes(report)


def test_a_declaration_written_with_universes_is_recorded_with_them(tmp_path: Path) -> None:
    """Lean records a structure's name with the universes written after it, as it does a usage's, though not a
    theorem's or a definition's."""
    project, build = _exact_project(tmp_path)
    source = _EXACT_SOURCE.replace("theorem top", "structure top.{u, v}")
    (project / _EXACT_PATH).write_text(source, encoding="utf-8")
    _write_ilean(build, "Project.Basic", source, _EXACT_USAGES, {**_EXACT_DEFINITIONS, "Project.top": "top.{u, v}"})

    report = render_site(project / "blueprint", tmp_path / "out", lean_root=project, ileans=build)

    assert "bp-lean-doc" in _top_block(tmp_path / "out")
    assert not _ilean_notes(report)


@pytest.mark.parametrize(
    "why",
    [
        "edited at a name", "edited past dot notation", "in the order Lean writes", "edited into a longer constant",
        "edited past a bare @", "failed in the build",
    ],
)
def test_a_name_written_on_past_a_dot_links_only_with_the_name_after_it(tmp_path: Path, why: str) -> None:
    """Lean records the name after a dot too (``mp`` in ``Nat.succ_le.mp``), so a name the file records with nothing
    after its dot stays text, and so does each name before it in that chain: the source writes on past what the
    build saw, perhaps into a constant declared since, or the name after the dot failed, as in a tactic alternative
    that failed. The rest of the declaration still links by the file."""
    project, build = _exact_project(tmp_path)
    if why == "failed in the build":
        # Lean resolved Finset, and nothing after it, in an alternative that failed.
        source = _EXACT_SOURCE.replace(" := sorry", " := by\n  first | exact Finset.not_mem_erase | trivial")
        usages = [*_EXACT_USAGES, ("Finset", 0, "Finset", "Mathlib.Data.Finset.Defs")]
        _write_ilean(build, "Project.Basic", source, usages, _EXACT_DEFINITIONS)
    elif why == "edited at a name":
        # The file records Nat where the source now writes Nat.Primes, and nothing at Primes.
        source = _EXACT_SOURCE.replace("Filter.{0} Nat)", "Filter.{0} Nat.Primes)")
    elif why == "edited into a longer constant":
        # The file records Base.succ, with succ as Nat.succ, where the source now writes a constant declared since,
        # in the blank line's place so that top stays where the file records it.
        built = _EXACT_SOURCE.replace("Base + 1", "Base.succ")
        usages = [*_EXACT_USAGES, ("succ", 0, "Nat.succ", "Init.Prelude")]
        _write_ilean(build, "Project.Basic", built, usages, _EXACT_DEFINITIONS)
        declared = "  x : Prop\ntheorem Base.succ.pos : True := trivial\ntheorem top"
        source = built.replace("Base.succ", "Base.succ.pos").replace("  x : Prop\n\ntheorem top", declared)
    elif why == "edited past a bare @":
        # Lean records a bare @id from the @ and again from the name, one start once the @ is left out.
        usages = [*_EXACT_USAGES, ("id", 0, "id", "Init.Prelude")]
        _write_ilean(build, "Project.Basic", _EXACT_SOURCE, usages, _EXACT_DEFINITIONS)
        source = _EXACT_SOURCE.replace("@id Nat", "@id.foo Nat")
    else:
        # The file records mp, after Nat.succ_le, where the source now writes mp.foo, so Nat.succ_le stays text too.
        source = _EXACT_SOURCE.replace("Nat.succ_le.mp h", "Nat.succ_le.mp.foo h")
        if why == "in the order Lean writes":
            # Lean sorts the file's references, so Iff.mp comes before Nat.succ_le.
            mp = ("mp", 0, "Iff.mp", "Init.Core")
            usages = [mp, *(usage for usage in _EXACT_USAGES if usage != mp)]
            _write_ilean(build, "Project.Basic", _EXACT_SOURCE, usages, _EXACT_DEFINITIONS)
    (project / _EXACT_PATH).write_text(source, encoding="utf-8")

    report = render_site(project / "blueprint", tmp_path / "out", lean_root=project, ileans=build)
    code = _top_block(tmp_path / "out")

    # A theorem's block leaves out its proof, where the failed alternative is.
    expected = {
        "edited at a name": "{0} Nat.Primes)",
        "edited past dot notation": "∧ Nat.succ_le.mp.foo h ∧",
        "in the order Lean writes": "∧ Nat.succ_le.mp.foo h ∧",
        "edited into a longer constant": "= Base.succ.pos ∧",
        "edited past a bare @": "∧ @id.foo Nat 0 = 0 ∧",
    }
    if why in expected:
        assert expected[why] in code
    assert "pattern=AlgebraicGeometry.IsIntegral#doc" in code
    assert not _ilean_notes(report)


def test_an_indented_theorem_links_names_on_its_first_line(tmp_path: Path) -> None:
    """A theorem's statement is shown without its first line's indent, which the build's columns count."""
    project = _project(tmp_path)
    source = (
        "namespace Project\n\n  def Base : Nat := 0\n\n"
        "  theorem top (x : Base = (0 : Nat)) : Base = 0 := x\n\nend Project\n"
    )
    (project / "Project/Basic.lean").write_text(source, encoding="utf-8")
    build = tmp_path / "build"
    usages = [
        ("Base", 1, "Project.Base", "Project.Basic"), ("Nat", 1, "Nat", "Init.Prelude"),
        ("Base", 2, "Project.Base", "Project.Basic"),
    ]
    _write_ilean(build, "Project.Basic", source, usages, {"Project.Base": "Base", "Project.top": "top"})

    render_site(project / "blueprint", tmp_path / "out", lean_root=project, ileans=build)
    code = _top_block(tmp_path / "out")

    # Mathlib's docs link only from the build's data, so the block was read with it.
    assert code.count('data-lean-name="Project.Base"') == 2 and code.count("pattern=Nat#doc") == 1


def test_a_private_constant_the_index_files_under_a_public_name_links_nothing(tmp_path: Path) -> None:
    """The ``.ilean`` file names a private constant by its file, so a public declaration elsewhere that shares its
    name is not the one it means, and a private constant of a documented package has no page."""
    project = _project(tmp_path)
    other = "namespace Project\n\ntheorem helper : True := trivial\n\nend Project\n"
    (project / "Project/Other.lean").write_text(other, encoding="utf-8")
    source = (
        "namespace Project\n\ndef Base : Nat := 0\n\nprivate def helper : Nat := 1\n\n"
        "theorem top : helper = Base + 1 ∧ secret ∧ (0 : Nat) = 0 := rfl\n\nend Project\n"
    )
    (project / "Project/Basic.lean").write_text(source, encoding="utf-8")
    build = tmp_path / "build"
    usages = [
        ("helper", 1, "_private.Project.Basic.0.Project.helper", "Project.Basic"),
        ("Base", 1, "Project.Base", "Project.Basic"),
        # Mathlib's documentation leaves out private constants.
        ("secret", 0, "_private.Mathlib.Order.Basic.0.secret", "Mathlib.Order.Basic"),
        ("Nat", 2, "Nat", "Init.Prelude"),
    ]
    _write_ilean(build, "Project.Basic", source, usages, {"Project.Base": "Base", "Project.top": "top"})

    render_site(project / "blueprint", tmp_path / "out", lean_root=project, ileans=build)
    code = _top_block(tmp_path / "out")

    # Only Nat links to the docs, which shows the build's data was read.
    assert 'data-lean-name="Project.Base"' in code and "Project.helper" not in code
    assert code.count("bp-lean-doc") == 1 and "pattern=Nat#doc" in code


def test_ilean_columns_count_utf16_code_units() -> None:
    assert lean_module._utf16_index("𝓕a", 2) == 1
    assert lean_module._utf16_index("𝓕a", 3) == 2
    assert lean_module._utf16_index("𝓕a", 1) is None
    assert lean_module._utf16_index("ab", 3) is None
    assert lean_module._utf16_index("", 0) == 0
    assert lean_module.declared_name("_private.Project.Basic.0.Project.helper") == "Project.helper"
    assert lean_module.declared_name("Project.helper") == "Project.helper"


def test_the_ilean_files_used_last_stay_read(monkeypatch: pytest.MonkeyPatch) -> None:
    read: list[str] = []

    def counted(self: object, path: Path) -> tuple[dict[int, object], dict[tuple[str, ...], object]]:
        read.append(path.stem)
        return {}, {}

    monkeypatch.setattr(lean_module.SourceLinker, "_read_ilean", counted)
    monkeypatch.setattr(lean_module, "_ILEAN_FILES", 2)
    linker = lean_module.SourceLinker(None, ileans=Path("build"))
    for name in "ABACA":
        linker._ilean(Path(f"{name}.lean"))

    assert read == ["A", "B", "C"]


def test_an_ilean_file_s_entries_of_another_shape_are_skipped() -> None:
    def key(constant: dict[str, object]) -> str:
        return json.dumps({"c": constant})

    data = {
        "references": {
            "not JSON": {"usages": [[0, 0, 0, 1, "M.x"]]},
            "[" * 100_000: {"usages": [[0, 0, 0, 1, "M.x"]]},
            key({"n": "M.no_module"}): {"usages": [[0, 0, 0, 1, "M.x"]]},
            key({"m": "M", "n": "M.no_entry"}): [[0, 0, 0, 1, "M.x"]],
            # Across lines, backwards, with a column that is not a number, and not a range at all.
            key({"m": "M", "n": "M.bad"}): {
                "definition": [2, 0, 3, 1],
                "usages": [[0, 0, 1, 1], [0, 5, 0, 3], [0, "0", 0, 1], "x"],
            },
            key({"m": "M", "n": "M.good"}): {"definition": [4, 4, 4, 8, "M.good"], "usages": [[1, 2, 1, 6, "M.good"]]},
        }
    }

    assert lean_module._ilean_records(data) == ({1: {2: (4, "M.good", "M")}}, {("M", "good"): (4, 4, 8)})


def test_a_field_an_argument_or_a_tactic_is_no_reference() -> None:
    """A field given or declared, a named argument, an attribute and tactics name no declaration in reach."""
    linked = lean_blocks_module._lean_code(
        "@[ext] { s with base := base, f (n := base) }\n  base : Nat\nx : List Base := base\ny :\n"
        "    Base := base decreasing_by simp_wf; base",
        lambda written, _at: f"[{written}]",
    )
    # An attribute is no reference; a result type before ``:=`` is, on its own line too.
    assert linked == (
        '@[ext] { [s] <span class="bp-lean-keyword">with</span> base := [base], [f] (n := [base]) }\n'
        '  base : [Nat]\nx : [List] [Base] := [base]\ny :\n'
        '    [Base] := [base] <span class="bp-lean-keyword">decreasing_by</span> simp_wf; base'
    )


def test_a_dependency_list_drops_its_separators(tmp_path: Path) -> None:
    """Every wrapped line of a Uses list ended in " ·", and a wrapped entry could leave its dot on a line of its own.

    Each entry starts with its status dot, so the list hides the separators between entries. A project that tracks
    no Lean writes its entries without a dot, and keeps them."""
    project = _project(tmp_path)
    roadmap = project / "blueprint/roadmap"
    write_annotated(roadmap / "blocker.md", "---\ndeclaration: theorem\n---\n\n# Blocker\n")
    write_annotated(
        roadmap / "top.md",
        "---\ndeclaration: theorem\nlean: Project.top\n---\n\n# Top\n\nThe main result.\n\n"
        "## Depends on\n\n- [Base](base.md)\n- [Blocker](blocker.md)\n",
    )
    render_site(project / "blueprint", tmp_path / "out", lean_root=project)
    page = (tmp_path / "out/wiki/README.md").read_text(encoding="utf-8")
    undotted = (
        '<div class="bp-dependency-body" id="undotted"><a class="bp-ref" href="#a">A</a> '
        '<span class="bp-ref-sep">·</span> <a class="bp-ref" href="#b">B</a></div>'
    )
    shown = styled(
        _page_html(page) + undotted,
        """return Array.from(document.querySelectorAll(".bp-dependency-body"), (list) => [list.id,
             Array.from(list.querySelectorAll(".bp-ref-sep"), (sep) => window.getComputedStyle(sep).display)]);""",
    )
    rendered = [display for list_id, displays in shown if list_id != "undotted" for display in displays]
    assert rendered and set(rendered) == {"none"}
    assert dict(shown)["undotted"] == [""]


def test_the_dependency_line_counts_both_directions(tmp_path: Path) -> None:
    project = _project(tmp_path)
    roadmap = project / "blueprint/roadmap"
    write_annotated(roadmap / "blocker.md", "---\ndeclaration: theorem\n---\n\n# Blocker\n")
    write_annotated(
        roadmap / "top.md",
        "---\ndeclaration: theorem\nlean: Project.top\n---\n\n# Top\n\nThe main result.\n\n"
        "## Depends on\n\n- [Base](base.md)\n\n"
        "## Proof depends on\n\n- [Base](base.md)\n- [Blocker](blocker.md)\n",
    )
    render_site(project / "blueprint", tmp_path / "out", lean_root=project)
    page = (tmp_path / "out/wiki/README.md").read_text(encoding="utf-8")
    top = page[page.index('id="top"'):]

    # A prerequisite of both the statement and the proof is counted once, and
    # the rows inside stay as they were.
    assert '<details class="bp-dependencies"><summary>Uses 2</summary>' in top
    rows = top[top.index("bp-dependency-body"):top.index("</details>")]
    keys = re.findall(r'<span class="bp-key">([^<]+)</span>', rows)
    assert keys == ["Statement uses", "Proof uses"]
    # A side with nothing on it is left out of the summary.
    assert page.count("<summary>Used by 1</summary>") == 2
    assert "Uses 0" not in page and "Used by 0" not in page
    assert "<summary>Dependencies</summary>" not in page


def test_a_dependency_line_and_a_lean_fold_are_touch_sized_targets() -> None:
    """On a touch screen each opens from a target at least 44px tall."""
    heights = styled(
        '<article class="md-typeset"><details class="bp-dependencies"><summary>Uses 2</summary></details>'
        '<details class="bp-lean-fold"><summary>Lean</summary></details></article>',
        """
        // jsdom applies no (pointer: coarse) query, so the rules under one are matched here.
        const coarse = Array.from(document.styleSheets[0].cssRules)
          .filter((rule) => rule.media && rule.media.mediaText.includes("pointer: coarse"))
          .flatMap((rule) => Array.from(rule.cssRules));
        return Array.from(document.querySelectorAll("details > summary"), (summary) => coarse
          .filter((rule) => summary.matches(rule.selectorText))
          .map((rule) => parseFloat(rule.style.getPropertyValue("min-height")) || 0));
        """,
    )
    assert len(heights) == 2 and all(max(found, default=0) >= 44 for found in heights)



def test_informal_links_get_rows_of_their_own_in_both_directions(tmp_path: Path) -> None:
    """An ``## Informally uses`` link is listed at both ends, after the rows status counts (#387)."""
    project = _project(tmp_path)
    roadmap = project / "blueprint/roadmap"
    write_annotated(roadmap / "cited.md", "---\ndeclaration: theorem\n---\n\n# Cited\n")
    write_annotated(
        roadmap / "top.md",
        "---\ndeclaration: theorem\nstatement: formalized\nproof: formalized\nlean: Project.top\n---\n\n"
        "# Top\n\nThe main result.\n\n## Depends on\n\n- [Base](base.md)\n\n"
        "## Informally uses\n\n- [Cited](cited.md)\n",
    )
    render_site(project / "blueprint", tmp_path / "out", lean_root=project)
    page = (tmp_path / "out/wiki/README.md").read_text(encoding="utf-8")

    def disclosure(node_id: str) -> str:
        # Only this statement's card: up to the next card, so a missing line cannot borrow a later one.
        start = page.index(f'data-autoform-node-id="{node_id}"')
        following = page.find('data-autoform-node-id="', start + 1)
        card = page[start:following if following >= 0 else len(page)]
        return card[card.index('<details class="bp-dependencies">'):card.index("</details>")]

    def keys(rows: str) -> list[str]:
        return re.findall(r'<span class="bp-key">([^<]+)</span>', rows)

    top, cited, base = disclosure("top"), disclosure("cited"), disclosure("base")
    # The counted side reads as before; the informal link is counted apart.
    assert "<summary>Uses 1 · Informal links 1</summary>" in top
    assert keys(top) == ["Statement uses", "Informally uses"]
    informal = top[top.index("Informally uses"):]
    assert 'title="informal use, which derived status does not count" ' in informal
    assert 'href="#cited">Cited</a>' in informal
    # The other end lists what informally uses it, which no row showed before.
    assert "<summary>Informal links 1</summary>" in cited
    assert keys(cited) == ["Informally used by"]
    assert 'href="#top">Top</a>' in cited
    assert "<summary>Used by 1</summary>" in base and keys(base) == ["Used by"]

def test_overview_carries_the_counts_without_a_separate_progress_page(tmp_path: Path) -> None:
    """Progress is folded in: the landing page states it, the integrated map colours it."""

    _render(tmp_path)
    overview = (tmp_path / "out/README.md").read_text(encoding="utf-8")

    # The landing page leads with where it stands; a chapter keeps the compact strip.
    # Everything is proved, so one sentence says it and no figure, bar or ready list repeats it.
    assert overview.index("bp-hero-title") < overview.index("bp-hero-status")
    assert '<p class="bp-hero-status">Every statement is fully proved.</p>' in overview
    for repeated in ("bp-hero-figures", "bp-hero-bar", "bp-figure-link", "bp-hero-kicker", "bp-hero-counts"):
        assert repeated not in overview
    # The figures speak the reader's nouns, not the authoring tool's.
    for retired in ("Scoped roadmap", "Ready now", "targets complete", "top-level milestones", "coverage contract</a>"):
        assert retired not in overview
    assert ">What the sources cover</a>" in overview
    assert '<span class="bp-hero-coverage-counts">1 source area: 1 not yet settled</span>' in overview
    assert 'href="coverage/index.html"' in overview
    assert 'role="img"' not in overview
    assert "items settled" not in overview
    chapter = (tmp_path / "out/wiki/README.md").read_text(encoding="utf-8")
    assert "<strong>2</strong> fully proved" in chapter
    # Progress stays on the landing page; the only summary link explains scope.
    assert "bp-progress-link" not in overview
    assert not (tmp_path / "out/progress.md").exists()


def test_statement_only_theorems_never_count_as_complete(tmp_path: Path) -> None:
    project = _project(tmp_path)
    roadmap = project / "blueprint/roadmap"
    (project / "Project" / "Blocker.lean").write_text(
        "namespace Project\n\ntheorem blocker : True := trivial\n\nend Project\n", encoding="utf-8"
    )
    blocker = roadmap / "blocker.md"
    write_annotated(
        blocker,
        "---\ndeclaration: theorem\nstatement: formalized\nlean: Project.blocker\n---\n\n# Blocker\n",
    )
    top = roadmap / "top.md"
    write_annotated(
        top,
        "---\ndeclaration: theorem\nstatement: formalized\nlean: Project.top\n---\n\n"
        "# Top\n\nThe main result.\n\n"
        "## Depends on\n\n- [Base](base.md)\n\n"
        "## Proof depends on\n\n- [Blocker](blocker.md)\n",
    )

    statuses = derive(load_graph(project / "blueprint"))
    assert statuses["blocker"].key == "can_prove"
    assert statuses["top"].key == "stated"

    render_site(project / "blueprint", tmp_path / "blocked", lean_root=project)
    blocked = (tmp_path / "blocked/README.md").read_text(encoding="utf-8")
    assert '<div class="bp-figure-note">1 of 3 statements</div>' in blocked

    write_annotated(
        blocker,
        "---\ndeclaration: theorem\nstatement: formalized\nproof: formalized\nlean: Project.blocker\n---\n\n"
        "# Blocker\n",
    )
    statuses = derive(load_graph(project / "blueprint"))
    assert statuses["top"].key == "can_prove"

    render_site(project / "blueprint", tmp_path / "ready", lean_root=project)
    ready = (tmp_path / "ready/README.md").read_text(encoding="utf-8")
    assert '<div class="bp-figure-note">2 of 3 statements</div>' in ready


def test_the_wide_hero_bar_takes_the_fully_proved_colour(tmp_path: Path) -> None:
    """The bar measures fully proved work, so it is painted as the status is everywhere else."""
    project = _project(tmp_path)
    write_annotated(
        project / "blueprint/roadmap/next.md",
        "---\ndeclaration: theorem\n---\n\n# Next\n\n## Depends on\n\n- [Top](top.md)\n",
    )
    graph = load_graph(project / "blueprint")
    coverage, _issues = render_module.load_coverage(project / "blueprint")

    wide = landing_module._render_hero("Book", "", graph, derive(graph), coverage=coverage, coverage_href="coverage/")

    assert '<span class="bp-swatch-fully_proved" style="width: 67%"></span>' in wide
    drawn = styled(wide, """const style = window.getComputedStyle(document.querySelector(".bp-hero-bar > span"));
        return [style.display, style.height, style.backgroundColor];""")
    [fully_proved] = [state for state in STATES if state.key == "fully_proved"]
    assert drawn == ["block", "100%", _rgb(fully_proved.stroke)]


@pytest.mark.parametrize(
    ("heading", "hero", "tab"),
    [
        (
            "Spaces $L^p$ and `simp`",
            'Spaces <span class="arithmatex">\\(L^p\\)</span> and <code>simp</code>',
            "Spaces Lᵖ and simp",
        ),
        # The reading label refuses an H1 with a link, so the hero reads its formula as text, as the tab does.
        ("Spaces $L^p$ via [Lebesgue](https://example.org)", "Spaces Lᵖ via Lebesgue", "Spaces Lᵖ via Lebesgue"),
        ("Notes on &lt;b&gt; tags", "Notes on &lt;b&gt; tags", "Notes on &#60;b&#62; tags"),
        ("$\\,$ $\\,$", "Blueprint", "Blueprint"),
    ],
    ids=["formula-and-code", "formula-beside-a-link", "escaped-markup", "reads-as-nothing"],
)
def test_the_hero_typesets_the_titles_formulas_and_code(tmp_path: Path, heading: str, hero: str, tab: str) -> None:
    """The landing page's title showed a formula's TeX as typed, delimiters and all, and code's backticks gone. The
    tab prints the page's declared title, where nothing typesets it, so there it stays text."""
    project = _project(tmp_path)
    readme = project / "blueprint/README.md"
    readme.write_text(readme.read_text(encoding="utf-8").replace("# Overview\n", f"# {heading}\n"), encoding="utf-8")

    render_site(project / "blueprint", tmp_path / "out", lean_root=project)

    overview = (tmp_path / "out/README.md").read_text(encoding="utf-8")
    assert f'<h1 class="bp-hero-title">{hero}</h1>' in overview
    assert get_data(overview)[1]["title"] == tab


def _informal_project(tmp_path: Path, setting: str) -> Path:
    """Three chapter levels, two results with no Lean fields, and reading notes that state nothing."""
    blueprint = tmp_path / "blueprint"
    subgroups = "roadmap/algebra/groups/subgroups"
    pages = {
        "README.md": "---\nkind: blueprint\n---\n\n# Informal notes\n\nNotes that track no Lean.\n\n"
        "- [Roadmap](roadmap/README.md)\n",
        "roadmap/README.md": f"---\n{setting}---\n\n# Roadmap\n\n- [Algebra](algebra/README.md)\n",
        "roadmap/algebra/README.md": "# Algebra\n\n- [Groups](groups/README.md)\n",
        "roadmap/algebra/groups/README.md": "# Groups\n\n- [Subgroups](subgroups/README.md)\n"
        "- [Reading notes](notes.md)\n",
        "roadmap/algebra/groups/notes.md": "# Reading notes\n\nWhy subgroups come first.\n",
        f"{subgroups}/README.md": "# Subgroups\n\n- [Subgroup](subgroup.md)\n- [Lagrange's theorem](lagrange.md)\n",
        f"{subgroups}/subgroup.md": "---\ndeclaration: def\n---\n\n# Subgroup\n\n"
        "A subset closed under the group operations.\n\n## Depends on\n\nNo prerequisites.\n",
        f"{subgroups}/lagrange.md": "---\ndeclaration: theorem\n---\n\n# Lagrange's theorem\n\n"
        "A subgroup's order divides the group's.\n\n## Depends on\n\n- [Subgroup](subgroup.md)\n",
        "coverage/README.md": "# Coverage\n\n| Area | Coverage | Evidence |\n| --- | --- | --- |\n"
        "| Groups | DECOMPOSED | [Groups](../roadmap/algebra/groups/README.md) |\n"
        "| Notes | DECOMPOSED | [Reading notes](../roadmap/algebra/groups/notes.md) |\n",
    }
    for relative, text in pages.items():
        (blueprint / relative).parent.mkdir(parents=True, exist_ok=True)
        write_annotated(blueprint / relative, text)
    return blueprint


@pytest.mark.parametrize("tracked", [True, False])
def test_a_project_that_tracks_no_lean_shows_no_lean_progress(tmp_path: Path, tracked: bool) -> None:
    """The landing page, chapters and statements keep their reading and lose every progress surface."""
    blueprint = _informal_project(tmp_path, "" if tracked else "tracks_lean: false\n")

    render_site(blueprint, tmp_path / "out")

    site = "\n".join(page.read_text(encoding="utf-8") for page in sorted((tmp_path / "out").rglob("*.md")))
    for surface in (
        "Fully proved",
        "Ready to work on",
        "Next up",
        'class="bp-mark"',
        "bp-progress-overview",
        'class="bp-ref bp-ref-',
    ):
        assert (surface in site) is tracked, surface
    # The statement box's rule takes its status colour from a class on the box.
    assert bool(re.search(r'class="bp-thmwrapper [^"]* bp-[a-z_]+"', site)) is tracked
    # The book's hero is the rail's, which has neither, tracked or not.
    assert "Formalization blueprint" not in site and "bp-hero-bar" not in site
    assert "Lagrange" in site and "Why subgroups come first." in site
    # The coverage view counts the declarations a chapter holds, not its
    # reading notes, in book order, with their states only when tracked; a row
    # that reaches only the notes keeps its evidence and lists nothing.
    coverage = (tmp_path / "out/coverage/README.md").read_text(encoding="utf-8")
    summary = "2 statements · 1 ready to state · 1 planned" if tracked else "2 statements"
    assert f"<summary>{summary}</summary>" in coverage and coverage.count("<details") == 1
    assert coverage.index('#subgroup"') < coverage.index('#lagrange"')
    assert (
        '<p markdown="span"><strong>Notes</strong></p>\n\n'
        '<p markdown="span">[Reading notes](../wiki/algebra/groups/notes.md)</p>\n'
    ) in coverage


@pytest.mark.parametrize("tracked", [True, False])
def test_a_project_that_tracks_no_lean_tells_the_shell_and_the_map(tmp_path: Path, tracked: bool) -> None:
    """Every page's shell container carries the attribute the explorer's stylesheet keys on, and the map's index a flag."""
    blueprint = _informal_project(tmp_path, "" if tracked else "tracks_lean: false\n")

    render_site(blueprint, tmp_path / "out")

    shells = [
        text for page in sorted((tmp_path / "out").rglob("*.md"))
        if 'class="bp-explorer-page"' in (text := page.read_text(encoding="utf-8"))
    ]
    # The book's pages; the explorer's old pages only send readers on to them.
    assert any("Why subgroups come first." in text for text in shells) and len(shells) > 2
    marked = [text for text in shells if '<div class="bp-explorer-page" data-tracks-lean="false" markdown="1">' in text]
    assert len(marked) == (0 if tracked else len(shells))
    index = json.loads((tmp_path / "out" / project_map.MAP_DIRECTORY / "index.json").read_text(encoding="utf-8"))
    assert index.get("tracks_lean", "absent") == ("absent" if tracked else False)


def test_the_shell_hides_its_status_filter_on_the_page_attribute() -> None:
    """A project that tracks no Lean has no status to filter by: the explorer's filter and its phone sheet's swatch
    are hidden there, and only there."""
    explorer = (
        '<div class="bp-dag-viewer"><div class="bp-dag-filters"></div>'
        '<div class="bp-dag-sheet-handle"><span class="bp-dag-swatch"></span></div></div>'
    )
    shown = styled(
        f'<div id="tracked">{explorer}</div><div id="untracked" data-tracks-lean="false">{explorer}</div>',
        """return Object.fromEntries(["tracked", "untracked"].map((id) => [id,
             [".bp-dag-filters", ".bp-dag-sheet-handle .bp-dag-swatch"].map((selector) =>
               window.getComputedStyle(document.querySelector(`#${id} ${selector}`)).display)]));""",
        explorer=True,
    )
    assert "none" not in shown["tracked"] and shown["untracked"] == ["none", "none"]


def test_a_hero_that_tracks_no_lean_keeps_its_claim_and_ways_in(tmp_path: Path) -> None:
    blueprint = _informal_project(tmp_path, "tracks_lean: false\n")
    graph = load_graph(blueprint)
    coverage, _issues = render_module.load_coverage(blueprint)

    for rail in (False, True):
        hero = landing_module._render_hero(
            "Notes", "", graph, derive(graph), coverage=coverage, coverage_href="coverage/", rail=rail,
            book_href="roadmap/",
        )
        for part in ("bp-hero-kicker", "bp-hero-figures", "bp-hero-status", "bp-hero-bar"):
            assert part not in hero, (rail, part)
        assert "Start reading" in hero and "What the sources cover" in hero

    tracked = load_graph(_informal_project(tmp_path / "tracked", ""))
    wide = landing_module._render_hero(
        "Notes", "", tracked, derive(tracked), coverage=coverage, coverage_href="coverage/"
    )
    assert "Formalization blueprint" in wide and "Fully proved" in wide and "bp-hero-bar" in wide


def test_a_hero_that_tracks_no_lean_shows_the_readmes_opening_prose(tmp_path: Path) -> None:
    """With no figures to show, the hero carries the README's paragraphs up to its first heading or list."""
    readme = "# Notes\n\nThese notes cover rings. They start from groups.\n\nEach chapter ends with exercises.\n\n## Plan\n\nLater.\n"
    coverage, _issues = render_module.load_coverage(_informal_project(tmp_path, "tracks_lean: false\n"))
    untracked = load_graph(_informal_project(tmp_path / "untracked", "tracks_lean: false\n"))
    tracked = load_graph(_informal_project(tmp_path / "tracked", ""))
    whole = ['<p class="bp-hero-lead">These notes cover rings. They start from groups.</p>',
             '<p class="bp-hero-lead">Each chapter ends with exercises.</p>']
    for rail in (False, True):
        hero = landing_module._render_hero(
            "Notes", readme, untracked, derive(untracked), coverage=coverage, coverage_href="coverage/", rail=rail
        )
        assert re.findall(r'<p class="bp-hero-lead">.*?</p>', hero) == whole, rail
        assert "Later" not in hero
        hero = landing_module._render_hero(
            "Notes", readme, tracked, derive(tracked), coverage=coverage, coverage_href="coverage/", rail=rail
        )
        assert re.findall(r'<p class="bp-hero-lead">.*?</p>', hero) == ['<p class="bp-hero-lead">These notes cover rings.</p>']


@pytest.mark.parametrize(("readme", "leads"), [
    ("# T\n\nOne. Two.\n\nThree with `x`.\n\n## H\n\nFour.\n", ["One. Two.", "Three with <code>x</code>."]),
    ("# T\n\nOne.\n\n- item\n\nTwo.\n", ["One."]),
    ("# T\n\n![badge](b.svg)\n\nOne.\n\n> A quote.\n\nTwo\n\n1. first\n\nThree.\n", ["One.", "Two"]),
    ("# T\n\n- item\n\nOne.\n", ["One."]),
])
def test_the_whole_lead_runs_from_the_first_paragraph_to_a_heading_or_list(readme: str, leads: list[str]) -> None:
    """Structure before the first paragraph is skipped; a heading or list after it ends the lead; other blocks are passed over."""
    assert landing_module._lead_paragraphs(readme, whole=True) == leads


@pytest.mark.parametrize("tracked", [True, False])
def test_a_project_that_tracks_no_lean_never_says_every_statement_is_fully_proved(
    tmp_path: Path, tracked: bool
) -> None:
    # Without Lean, only results already in Mathlib are fully proved.
    blueprint = _informal_project(tmp_path, "" if tracked else "tracks_lean: false\n")
    for page in blueprint.rglob("*.md"):
        text = annotated_text(page)
        if "declaration:" in text:
            write_annotated(page, text.replace("---\ndeclaration:", "---\nmathlib: true\ndeclaration:", 1))
    graph = load_graph(blueprint)
    coverage, _issues = render_module.load_coverage(blueprint)

    hero = landing_module._render_hero("Notes", "", graph, derive(graph), coverage=coverage, coverage_href="coverage/")

    assert ("Every statement is fully proved." in hero) is tracked


def test_the_ready_figure_links_the_list_of_exactly_what_it_counts(tmp_path: Path) -> None:
    """The figure opens the explorer's list filtered to the states it counts."""
    project = _project(tmp_path)
    _edit(project / "blueprint/README.md", "# Overview\n", "# Overview\n\nA short claim.\n")
    roadmap = project / "blueprint/roadmap"
    write_annotated(
        roadmap / "next.md",
        "---\ndeclaration: theorem\n---\n\n# Next\n\n## Depends on\n\n- [Top](top.md)\n",
    )
    write_annotated(
        roadmap / "later.md",
        "---\ndeclaration: theorem\n---\n\n# Later\n\n## Depends on\n\n- [Next](next.md)\n",
    )
    # A stated theorem on proved ground is ready to prove, so both ready states are counted.
    (project / "Project" / "Formal.lean").write_text(
        "namespace Project\n\ntheorem formal : True := trivial\n\nend Project\n", encoding="utf-8"
    )
    write_annotated(
        roadmap / "formal.md",
        "---\ndeclaration: theorem\nstatement: formalized\nlean: Project.formal\n---\n\n# Formal\n\n"
        "## Depends on\n\n- [Top](top.md)\n",
    )

    render_site(project / "blueprint", tmp_path / "out", lean_root=project)

    overview = (tmp_path / "out/README.md").read_text(encoding="utf-8")
    # Through the site's own Markdown, the links come out whole and add no paragraphs.
    page = html5lib.parse(
        site_converter().convert(overview.split("\n---\n", 1)[1]), treebuilder="etree", namespaceHTMLElements=False
    )
    hero = next(el for el in page.iter() if el.get("class") == "bp-hero")
    assert not [el for el in hero.iter() if el.tag == "p" and not el.get("class")]
    assert [el.get("class") for el in hero.iter() if el.tag in {"p", "a"}][:2] == ["bp-hero-lead", "bp-intro-book"]
    [link] = [el for el in hero.iter() if "bp-figure-link" in (el.get("class") or "").split()]
    assert [child.get("class") for child in link] == ["bp-figure-value", "bp-figure-label", "bp-figure-note"]
    assert link.get("href") == "wiki/index.html#view=list&status=can_state,can_prove"
    # The list the link asks for, rebuilt as the explorer filters it, is what the figure counts.
    states = set(parse_qs(urlsplit(link.get("href")).fragment)["status"][0].split(","))
    index = json.loads((tmp_path / "out/dependencies/index.json").read_text(encoding="utf-8"))
    ready = sorted(r["id"] for r in index["nodes"] if r.get("result") and r["status"] in states)
    assert ready == ["formal", "next"]
    assert {r["status"] for r in index["nodes"] if r["id"] in ready} == {"can_prove", "can_state"}
    assert int(link[0].text.replace(",", "")) == len(ready)


def test_completion_requires_every_dependency_to_be_fully_proved(tmp_path: Path) -> None:
    project = _project(tmp_path)
    write_annotated(project / "blueprint/roadmap/base.md", "---\n---\n\n# Base\n\nAn unfinished prerequisite.\n")

    statuses = derive(load_graph(project / "blueprint"))
    assert statuses["top"].proved
    assert not statuses["top"].fully_proved

    render_site(project / "blueprint", tmp_path / "out", lean_root=project)

    overview = (tmp_path / "out/README.md").read_text(encoding="utf-8")
    assert '<div class="bp-figure-note">0 of 1 statement</div>' in overview
    assert '<div class="bp-figure-value">0%</div>' in overview
    # Nothing is ready, so the second figure is a label alone and opens no list.
    second = overview.split('class="bp-hero-figures">', 1)[1].split('<div class="bp-figure">')[2]
    assert re.match(r'<div class="bp-figure-label">[^<]+</div></div></div>', second)
    assert "Ready to work on" not in overview
    assert "bp-figure-link" not in overview


def test_definitions_and_mathlib_marked_targets_count_as_complete(tmp_path: Path) -> None:
    project = _project(tmp_path)
    write_annotated(
        project / "blueprint/roadmap/upstream.md",
        "---\ndeclaration: theorem\nmathlib: true\n"
        "mathlib_declaration: Nat.add_comm\n"
        "mathlib_file: Mathlib/Data/Nat/Basic.lean\n"
        "---\n\n# Upstream\n",
    )

    render_site(project / "blueprint", tmp_path / "out", lean_root=project)

    overview = (tmp_path / "out/README.md").read_text(encoding="utf-8")
    assert '<p class="bp-hero-status">Every statement is fully proved.</p>' in overview


def test_a_mathlib_article_shows_its_mathlib_declarations_as_text(tmp_path: Path) -> None:
    project = _project(tmp_path)
    article = "---\ndeclaration: theorem\nmathlib: true\n{names}---\n\n# Upstream\n"
    upstream = project / "blueprint/roadmap/upstream.md"
    write_annotated(upstream, article.format(names=""))
    without = render_site(project / "blueprint", tmp_path / "without", lean_root=project)
    # An annotation keeps the file's module on the first Mathlib name, so the file comes with the names.
    names = "mathlib_declaration: add_comm, «a<b&c»\nmathlib_file: Mathlib/Algebra/Group/Defs.lean\n"
    write_annotated(upstream, article.format(names=names))
    shown = render_site(project / "blueprint", tmp_path / "shown", lean_root=project)

    row = (
        '<div class="bp-row"><span class="bp-key">Mathlib</span>'
        '<span class="bp-value"><code>add_comm</code> · <code>«a&lt;b&amp;c»</code></span></div>'
    )
    page = (tmp_path / "shown/wiki/README.md").read_text(encoding="utf-8")
    assert page.count(row) == 1
    # The row is the page's only change, and --require-declarations ignores it.
    before = (tmp_path / "without/wiki/README.md").read_text(encoding="utf-8")
    assert page.replace(f'<div class="bp-meta">{row}</div>\n', "") == before
    assert (shown.unresolved, shown.warnings) == (
        without.unresolved,
        without.warnings,
    )


def test_completion_percentage_reserves_100_for_complete_work() -> None:
    assert _completion_percentage(0, 200) == 0
    assert _completion_percentage(1, 200) == 1
    assert _completion_percentage(199, 200) == 99
    assert _completion_percentage(200, 200) == 100
    assert _completion_percentage(0, 0) == 0


def test_coverage_summary_tracks_every_canonical_disposition() -> None:
    assert set(_COVERAGE_SUMMARY_ORDER) == set(COVERAGE_DISPOSITIONS)
    assert len(_COVERAGE_SUMMARY_ORDER) == len(COVERAGE_DISPOSITIONS)
    assert _COVERAGE_SUMMARY_ORDER[0] == "DECOMPOSED"
    # Every disposition has its reader's words, so a new one cannot fail render.
    assert set(coverage_view_module._COVERAGE_WORDS) == set(COVERAGE_DISPOSITIONS)
    # Counts carry thousands separators.
    entries = tuple(CoverageEntry(f"Area {n}", "MAPPED", "Pending", n) for n in range(1234))
    summary = coverage_view_module._coverage_summary(CoverageSummary(COVERAGE_SCHEMA, "README.md", "0" * 64, entries))
    assert summary.startswith("1,234 ") and " 1,234 " in summary


@pytest.mark.parametrize(("dispositions", "line"), [
    (["DECOMPOSED"], "1 source area, split into statements"),
    (["DECOMPOSED"] * 3, "3 source areas, all split into statements"),
    (["DECOMPOSED", "MAPPED", "OUT"], "1 of 3 source areas split into statements · 1 not yet settled · 1 out of scope"),
    (["MAPPED", "MAPPED"], "2 source areas: 2 not yet settled"),
])
def test_the_coverage_line_says_how_many_source_areas_are_split(dispositions: list[str], line: str) -> None:
    """Every project's landing says how many of its source areas are split into statements, "all" or "N of M"."""
    entries = tuple(CoverageEntry(f"Area {n}", disposition, "Why", n) for n, disposition in enumerate(dispositions))
    assert coverage_view_module._coverage_summary(CoverageSummary(COVERAGE_SCHEMA, "README.md", "0" * 64, entries)) == line


def test_module_catalog_is_separate_from_formalization_progress(
    tmp_path: Path,
) -> None:
    project = _project(tmp_path)
    sources = project / "blueprint/sources"
    sources.mkdir()
    (sources / "catalog.md").write_text("# Project.Basic declarations\n", encoding="utf-8")
    write_annotated(
        project / "blueprint/roadmap/catalog.md",
        "---\ncatalog: module\nlean: Project.Base\nstatement: formalized\n"
        "proof: formalized\n---\n\n# Existing module\n\n"
        "A checked inventory of an existing Lean module.\n\n"
        "## Sources\n\n- [Declaration ledger](../sources/catalog.md)\n",
    )
    coverage = project / "blueprint/coverage/README.md"
    coverage.write_text(
        coverage.read_text(encoding="utf-8")
        + "| Existing module | INVENTORIED | [Catalog](../roadmap/catalog.md) |\n",
        encoding="utf-8",
    )
    # One open theorem keeps the figures, so the statement count shows.
    write_annotated(
        project / "blueprint/roadmap/open.md",
        "---\ndeclaration: theorem\n---\n\n# Open\n\n## Depends on\n\n- [Top](top.md)\n",
    )
    _edit(project / "blueprint/roadmap/README.md", "- [Top](top.md)\n", "- [Top](top.md)\n- [Open](open.md)\n")

    render_site(project / "blueprint", tmp_path / "out")

    overview = (tmp_path / "out/README.md").read_text(encoding="utf-8")
    # The catalog is no statement, so the three targets are all of them.
    assert '<div class="bp-figure-note">2 of 3 statements</div>' in overview
    assert "of 4 statements" not in overview
    assert '<p class="bp-hero-counts">1 module inventory</p>' in overview
    assert not (tmp_path / "out/wiki/catalog.md").exists()
    graph = load_graph(project / "blueprint")
    roadmap = project_view(graph, derive(graph)).nodes[0]
    assert roadmap.item_count == 4
    assert roadmap.status_counts == (("fully_proved", 2), ("can_state", 1), ("inventory_checked", 1))
    chapter = (tmp_path / "out/wiki/README.md").read_text(encoding="utf-8")
    assert (
        '<span class="bp-thmcaption" data-search-exclude>Module</span><span class="bp-thmtitle">Existing module</span>'
    ) in chapter
    assert "A checked inventory of an existing Lean module." in chapter
    assert "<strong>2</strong> fully proved" in chapter
    # A catalog can list hundreds of names, so search gets none beyond its Lean row: only base's card lists it.
    assert chapter.count('<div class="bp-search-names" hidden>Project.Base</div>') == 1
    # No slot places the catalog, and it is no formalization target.
    assert chapter.index("## Module inventories") < chapter.index('id="catalog"')
    assert "Other statements" not in chapter


def test_catalog_slot_with_bracketed_inline_code_is_absorbed(
    tmp_path: Path,
) -> None:
    project = _project(tmp_path)
    sources = project / "blueprint/sources"
    sources.mkdir()
    (sources / "catalog.md").write_text("# Project.Basic declarations\n", encoding="utf-8")
    write_annotated(
        project / "blueprint/roadmap/catalog.md",
        "---\ncatalog: module\nlean: Project.Base\nstatement: formalized\n"
        "proof: formalized\n---\n\n# Existing module on `[0,1]^n`\n\n"
        "A checked inventory with bracketed mathematics in its title.\n\n"
        "## Sources\n\n- [Declaration ledger](../sources/catalog.md)\n",
    )
    roadmap = project / "blueprint/roadmap/README.md"
    roadmap.write_text(
        roadmap.read_text(encoding="utf-8")
        + "\n## Existing modules\n\n"
        "- [Existing module on `[0,1]^n`](catalog.md)\n",
        encoding="utf-8",
    )
    coverage = project / "blueprint/coverage/README.md"
    coverage.write_text(
        coverage.read_text(encoding="utf-8")
        + "| Existing module | INVENTORIED | [Catalog](../roadmap/catalog.md) |\n",
        encoding="utf-8",
    )

    render_site(project / "blueprint", tmp_path / "out")

    chapter = (tmp_path / "out/wiki/README.md").read_text(encoding="utf-8")
    assert not (tmp_path / "out/wiki/catalog.md").exists()
    assert "](catalog.md)" not in chapter
    assert 'id="catalog"' in chapter
    assert "A checked inventory with bracketed mathematics in its title." in chapter
    assert chapter.index("## Existing modules") < chapter.index('id="catalog"')
    assert "- [Existing module on" not in chapter
    assert "## Other statements" not in chapter
    assert "## Module inventories" not in chapter


def test_a_catalog_links_a_few_lean_names_and_counts_the_rest() -> None:
    """A catalog's heading carried one identical code icon per public name, in a
    row that could not wrap, so a real inventory overflowed the page."""
    names = [f"Project.lemma_{index:02d}" for index in range(40)]
    node = SimpleNamespace(id="catalog", lean=", ".join(names), catalog="module")
    linker = SimpleNamespace(
        url=lambda name: f"{_REPOSITORY}/blob/abc/Project.lean#{name}", location=lambda name: None
    )

    icons, rows, linked, unresolved = lean_blocks_module._lean_presentation(node, linker)

    assert (icons, linked, unresolved) == ("", 40, [])
    [(key, value)] = rows
    assert key == "Lean"
    assert value.count("<code>") == 8
    assert value.startswith(f'<a href="{_REPOSITORY}/blob/abc/Project.lean#Project.lemma_00"><code>')
    assert value.endswith("<code>Project.lemma_07</code></a> and 32 more, listed in its declaration ledger")


def test_partial_module_catalog_is_not_reported_as_dispatchable_work(tmp_path: Path) -> None:
    project = _project(tmp_path)
    sources = project / "blueprint/sources"
    sources.mkdir()
    (sources / "catalog.md").write_text("# Project.Base declarations\n", encoding="utf-8")
    write_annotated(
        project / "blueprint/roadmap/catalog.md",
        "---\ncatalog: module\nlean: Project.Base\nstatement: formalized\n---\n\n"
        "# Existing module\n\nAn incomplete module inventory.\n\n"
        "## Sources\n\n- [Declaration ledger](../sources/catalog.md)\n",
    )
    coverage = project / "blueprint/coverage/README.md"
    coverage.write_text(
        coverage.read_text(encoding="utf-8")
        + "| Existing module | INVENTORIED | [Catalog](../roadmap/catalog.md) |\n",
        encoding="utf-8",
    )
    # One open theorem is the only ready work, so the catalog must not add to it.
    write_annotated(
        project / "blueprint/roadmap/open.md",
        "---\ndeclaration: theorem\n---\n\n# Open\n\n## Depends on\n\n- [Top](top.md)\n",
    )

    render_site(project / "blueprint", tmp_path / "out")

    overview = (tmp_path / "out/README.md").read_text(encoding="utf-8")
    assert '<div class="bp-figure-note">2 of 3 statements</div>' in overview
    ready = re.findall(r'class="bp-figure bp-figure-link"[^>]*><span class="bp-figure-value">([^<]*)<', overview)
    assert ready == ["1"]


def test_the_module_inventory_figure_counts_inventories_and_hides_at_zero(tmp_path: Path) -> None:
    """The figure counts every catalog, checked or not, so it says inventoried.

    A project without catalogs has nothing to report there, and a 0 beside the
    targets would read as missing work.
    """
    project = _project(tmp_path)
    render_site(project / "blueprint", tmp_path / "plain", lean_root=project)
    assert "Module inventories" not in (tmp_path / "plain/README.md").read_text(encoding="utf-8")

    sources = project / "blueprint/sources"
    sources.mkdir()
    (sources / "catalog.md").write_text("# Project.Base declarations\n", encoding="utf-8")
    write_annotated(
        project / "blueprint/roadmap/catalog.md",
        "---\ncatalog: module\nlean: Project.Base\nstatement: formalized\n---\n\n"
        "# Existing module\n\nA module inventory that is not yet checked.\n\n"
        "## Sources\n\n- [Declaration ledger](../sources/catalog.md)\n",
    )
    coverage = project / "blueprint/coverage/README.md"
    coverage.write_text(
        coverage.read_text(encoding="utf-8")
        + "| Existing module | INVENTORIED | [Catalog](../roadmap/catalog.md) |\n",
        encoding="utf-8",
    )
    render_site(project / "blueprint", tmp_path / "inventoried", lean_root=project)

    overview = (tmp_path / "inventoried/README.md").read_text(encoding="utf-8")
    # The rail counts the inventory once, in its line of counts, not as a hidden figure too.
    assert '<p class="bp-hero-counts">1 module inventory</p>' in overview
    assert "Module inventories" not in overview
    # A hero without the rail shows it as a figure.
    graph = load_graph(project / "blueprint")
    coverage, _issues = render_module.load_coverage(project / "blueprint")
    wide = landing_module._render_hero("Book", "", graph, derive(graph), coverage=coverage, coverage_href="coverage/")
    assert (
        '<div class="bp-figure-value">1</div>'
        '<div class="bp-figure-label">Module inventories</div>'
        '<div class="bp-figure-note">existing Lean modules inventoried</div>'
    ) in wide
    assert "bp-hero-counts" not in wide


def test_an_unclassified_catalog_warning_names_the_contract_once(tmp_path: Path) -> None:
    """A coverage-role issue with no line already names the contract.

    A catalog that no INVENTORIED row reaches has no contract line to cite,
    and its warning read "coverage contract: coverage contract leaves ...".
    """
    project = _project(tmp_path)
    sources = project / "blueprint/sources"
    sources.mkdir()
    (sources / "catalog.md").write_text("# Project.Base declarations\n", encoding="utf-8")
    write_annotated(
        project / "blueprint/roadmap/catalog.md",
        "---\ncatalog: module\n---\n\n"
        "# Existing module\n\nA module inventory that no coverage row reaches.\n\n"
        "## Sources\n\n- [Declaration ledger](../sources/catalog.md)\n",
    )

    report = render_site(project / "blueprint", tmp_path / "out", lean_root=project)

    assert report.warnings == [
        "coverage contract leaves 1 catalog article outside INVENTORIED evidence "
        "(roadmap/catalog.md); link each inventory area directly or through a containing roadmap article"
    ]


def test_render_refuses_while_frontmatter_holds_facts_and_keeps_the_last_site(tmp_path: Path) -> None:
    """A site built without the facts would publish their articles with none, so render writes nothing."""
    project = _project(tmp_path)
    out = tmp_path / "out"
    render_site(project / "blueprint", out, lean_root=project)
    before = {path: path.read_bytes() for path in out.rglob("*") if path.is_file()}
    old = project / "blueprint/roadmap/old.md"
    old.write_text("---\ndeclaration: theorem\n---\n\n# Old\n\nA result.\n", encoding="utf-8")

    with pytest.raises(PublicationError) as refused:
        render_site(project / "blueprint", out, lean_root=project)

    assert refused.value.issues == (
        f"render writes no site that would show articles without their facts: {UNREAD_FACTS} (1): old",
    )
    assert {path: path.read_bytes() for path in out.rglob("*") if path.is_file()} == before


def test_a_topic_of_unchecked_catalogs_counts_each_as_a_pending_inventory(tmp_path: Path) -> None:
    """The atlas counts every catalog that the hero above it counts.

    Scope items counted only checked catalogs, so a topic made of catalogs not
    yet checked read "0 items" under a hero that counted three: a blank status
    treatment, the smallest topic card, and catalog nodes that presented as ready to state.
    The book shows each catalog as the explorer does,
    and a reference to one is drawn as neutrally as the catalog itself.
    """
    blueprint = tmp_path / "blueprint"
    library = blueprint / "roadmap/library"
    library.mkdir(parents=True)
    (blueprint / "README.md").write_text("# Book\n\n- [Roadmap](roadmap/README.md)\n", encoding="utf-8")
    (blueprint / "roadmap/README.md").write_text("# Roadmap\n\n- [Library](library/README.md)\n", encoding="utf-8")
    (library / "README.md").write_text("# Library\n", encoding="utf-8")
    (blueprint / "sources").mkdir()
    (blueprint / "sources/library.md").write_text("# Library declarations\n", encoding="utf-8")
    for name in ("a", "b", "c"):
        write_annotated(
            library / f"{name}.md",
            f"---\ncatalog: module\n---\n\n# Module {name.upper()}\n\n"
            "## Sources\n\n- [Declaration ledger](../../sources/library.md)\n",
        )
    with (library / "b.md").open("a", encoding="utf-8") as stream:
        stream.write("\n## Depends on\n\n- [Module A](a.md)\n")
    coverage = blueprint / "coverage/README.md"
    coverage.parent.mkdir()
    coverage.write_text(
        "# Coverage\n\n| Area | Coverage | Evidence |\n| --- | --- | --- |\n"
        "| Library | INVENTORIED | [Library](../roadmap/library/README.md) |\n",
        encoding="utf-8",
    )
    out = tmp_path / "out"

    render_site(blueprint, out)

    overview = (out / "README.md").read_text(encoding="utf-8")
    assert '<p class="bp-hero-status">No statements yet.</p>' in overview
    assert '<p class="bp-hero-counts">3 module inventories</p>' in overview
    topic = json.loads((out / "dependencies.json").read_text(encoding="utf-8"))["nodes"][0]
    assert topic["id"] == "scope:library"
    # An inventory never sets a scope's own status.
    assert topic["status"] == "planned"
    graph = load_graph(blueprint)
    view = project_view(graph, derive(graph)).nodes[0]
    assert view.status_counts == (("inventory_pending", 3),) and view.item_count == 3
    alias = (out / "dependencies.html").read_text(encoding="utf-8")
    assert 'data-page-href="wiki/index.html"' in alias
    assert "Module A" not in alias
    chapter = json.loads((out / "dependencies/chapters/library.json").read_text(encoding="utf-8"))
    assert {node["id"]: node["status"] for node in chapter["nodes"]} == dict.fromkeys(
        ("library/a", "library/b", "library/c"), "inventory_pending"
    )
    assert chapter["palette"]["inventory_pending"]["label"] == "inventory pending"
    book = (out / "wiki/library/README.md").read_text(encoding="utf-8")
    for name in ("a", "b", "c"):
        assert f'<div class="bp-thmwrapper theorem-style-definition bp-planned" data-autoform-node-id="library/{name}" ' in book
        assert f'<h4 class="bp-thmheading" id="{name}">' in book
    assert book.count('role="img" aria-label="inventory pending"') == 3
    assert "bp-mark-label" not in book
    assert (
        '<a class="bp-ref bp-ref-planned" title="1 statement dependency" href="#a">Module A</a>'
    ) in book
    assert "ready to state" not in book


def test_the_landing_page_preserves_its_full_reading_hero_in_one_integrated_shell(
    tmp_path: Path,
) -> None:
    """A blueprint's subject is the shape of the project, not its front matter.

    The page stacked a hero, a framed map card with a title of its own, the
    explorer's own title inside the card and a legend under it. The full hero
    now remains readable without JavaScript and moves into the shared reading
    pane when the single integrated shell starts.
    """
    _render(tmp_path)
    overview = (tmp_path / "out/README.md").read_text(encoding="utf-8")

    # The sidebar would hold a single "Home" entry here, so the page drops it.
    front = overview.split("---")[1]
    assert all(f"  - {part}" in front for part in ("navigation", "toc"))
    # The theme replaces Material's footer block, so hiding it would do nothing.
    assert "footer" not in front
    assert 'data-graph-src="dependencies.json"' in overview
    assert overview.index('class="bp-reading-source"') < overview.index('class="bp-landing-intro"')
    assert overview.index('class="bp-landing-intro"') < overview.index('class="bp-dag-viewer"')
    intro = overview.split('class="bp-landing-intro"', 1)[1]
    # The way into the book comes straight after the claim, before the progress.
    assert intro.index("bp-hero-title") < intro.index("bp-intro-book") < intro.index("bp-hero-status")
    assert '<a class="bp-intro-book" href="wiki/index.html">Start reading</a>' in intro
    # The hero's title is the page's one heading.
    assert overview.count("<h1") == 1 and "\n# " not in overview
    # The page's stage holds the whole-project map, so the hero no longer links it.
    for retired in (
        "bp-map", "bp-intro-map", 'class="bp-landing"', "open full-page", "## Status breakdown", "## Contents",
        "```mermaid", 'class="mermaid',
    ):
        assert retired not in overview
    assert overview.count("blueprint-dag.js") == 1
    assert overview.count('class="bp-explorer-page"') == overview.count('class="bp-reading-source"') == 1
    assert 'data-page-href="index.html"' in overview
    assert (tmp_path / "out/dependencies.json").is_file()


def test_the_rail_hero_keeps_two_figures_and_the_coverage_counts_and_hides_nothing(tmp_path: Path) -> None:
    """The compact hero emits only what it shows, in the complete reading source.

    The integrated shell must not restore a second hero inside the legacy rail
    just to retain the compact figures introduced by the standalone explorer.
    """
    project = _project(tmp_path)
    write_annotated(
        project / "blueprint/roadmap/next.md",
        "---\ndeclaration: theorem\n---\n\n# Next\n\n## Depends on\n\n- [Top](top.md)\n",
    )
    render_site(project / "blueprint", tmp_path / "out", lean_root=project)
    overview = (tmp_path / "out/README.md").read_text(encoding="utf-8")
    assert overview.count('class="bp-reading-source"') == overview.count('class="bp-landing-intro"') == 1
    assert 'class="bp-dag-intro bp-landing-intro"' not in overview
    assert overview.index('class="bp-reading-source"') < overview.index('class="bp-landing-intro"')
    intro = overview.split('class="bp-landing-intro"', 1)[1].split('class="bp-dag-viewer"', 1)[0]
    # Two figures, the coverage counts beside their link, and no markup the stylesheet would hide.
    figures = intro.split('class="bp-hero-figures">', 1)[1]
    assert re.findall(r'class="bp-figure-label">([^<]+)<', figures) == ["Fully proved", "Ready to work on"]
    assert intro.index("bp-hero-figures") < intro.index("bp-hero-coverage-counts") < intro.index("bp-hero-coverage-link")
    for hidden in ("bp-hero-kicker", "bp-hero-bar", "bp-hero-counts", "bp-hero-rule"):
        assert hidden not in intro


def test_the_landing_hero_links_a_lower_case_sources_readme_by_its_own_name(tmp_path: Path) -> None:
    """MkDocs serves only README.md, spelled so, as its folder's index, so the
    hero links sources/readme.md where MkDocs writes it."""
    project = _with_source_notes(tmp_path)
    (project / "blueprint/sources/readme.md").write_text("# Reading list\n", encoding="utf-8")

    render_site(project / "blueprint", tmp_path / "out", lean_root=project)

    landing = (tmp_path / "out/README.md").read_text(encoding="utf-8")
    assert '<a class="bp-hero-sources-link" href="sources/readme.html">' in landing


def test_the_landing_hero_links_the_sources_page_beside_the_coverage_view(tmp_path: Path) -> None:
    """The Sources page, sources/README.md, is linked from the hero beside the
    coverage view, so a reader with the explorer running reaches the notes
    too (#593). A project with no such page gets no link."""
    project = _with_source_notes(tmp_path)
    render_site(project / "blueprint", tmp_path / "bare", lean_root=project)
    (project / "blueprint/sources/README.md").write_text("# Reading list\n\n- [Paper](paper.md)\n", encoding="utf-8")

    render_site(project / "blueprint", tmp_path / "out", lean_root=project)

    hero = (tmp_path / "out/README.md").read_text(encoding="utf-8").split('class="bp-hero-coverage"', 1)[1].split("</div>", 1)[0]
    # One item, so the two wrap together, and a space between them for a reader that drops the styles.
    assert (
        '<span class="bp-hero-coverage-links"><a class="bp-hero-coverage-link" href="coverage/index.html">What the '
        'sources cover</a> <a class="bp-hero-sources-link" href="sources/index.html">Source notes</a></span>'
    ) in hero
    assert "bp-hero-sources-link" not in (tmp_path / "bare/README.md").read_text(encoding="utf-8")


@pytest.mark.parametrize(("readme", "lead"), [
    (
        "# Zeta\n\nThis formalizes the preprint ([Zenodo 1](https://zenodo.org/records/1)), which claims more. Next.\n",
        "This formalizes the preprint (Zenodo 1), which claims more.",
    ),
    ("# Rings\n\nA ring, i.e. A unital one, is commutative here. Later prose.\n", "A ring, i.e. A unital one, is commutative here."),
    (
        "# Zeta\n\nWe prove $\\zeta(7) < 2$ is irrational. Later prose.\n",
        'We prove <span class="arithmatex">\\(\\zeta(7) &lt; 2\\)</span> is irrational.',
    ),
    ("# T\n\nWe prove Theorem A. Then we stop.\n", "We prove Theorem A."),
    ("# T\n\nWe cite Luis H. Gallardo. Then we stop.\n", "We cite Luis H. Gallardo."),
    (
        "# T\n\nWe study *the $p$-adic numbers* in `$x$`. Then we stop.\n",
        'We study <em>the <span class="arithmatex">\\(p\\)</span>-adic numbers</em> in <code>$x$</code>.',
    ),
    (
        "# T\n\nWe prove $[X,Y](f) = X(Yf) - Y(Xf)$ for vector fields. Then more.\n",
        'We prove <span class="arithmatex">\\([X,Y](f) = X(Yf) - Y(Xf)\\)</span> for vector fields.',
    ),
    ("# T\n\nRun `simp [h](x)` to close it. Then more.\n", "Run <code>simp [h](x)</code> to close it."),
    ("# T\n\nWe use `a * b = b * a` and *this*. Then more.\n", "We use <code>a * b = b * a</code> and <em>this</em>."),
    ("# T\n\nThis formalizes [the preprint][arxiv]. Then more.\n\n[arxiv]: https://arxiv.org/abs/1\n", "This formalizes the preprint."),
    ("# T\n\nSee [[Target|the target]] and [[Other]]. Then more.\n", "See the target and Other."),
    (
        '# T\n\n<!-- note -->\n\n[![CI](https://x/badge.svg)](https://x/actions)\n\n<p align="center">x</p>\n\nWe prove X. Then more.\n',
        "We prove X.",
    ),
    ("# T\n\nWe show $a. B$ holds. Then we stop.\n", 'We show <span class="arithmatex">\\(a. B\\)</span> holds.'),
    ("# T\n\nSee Hartshorne Ch. II for the setup. Then we stop.\n", "See Hartshorne Ch. II for the setup."),
    ("# T\n\nWe follow the notes of J. S. Milne. Then we stop.\n", "We follow the notes of J. S. Milne."),
    ("# T\n\nWe compare rings vs. Fields here. Then we stop.\n", "We compare rings vs. Fields here."),
    ("# T\n\nWe assume CH. Then we stop.\n", "We assume CH."),
    ("# T\n\nWe prove X[^1]. Then more.\n\n[^1]: A footnote.\n", "We prove X[^1]."),
    ("# T\n\nWe prove\n$$\nx = 1.\n$$\nfor all x. Then more.\n", "We prove $$ x = 1. $$ for all x."),
    ("# T\n\nThis is due to Smith et al. Then we stop.\n", "This is due to Smith et al."),
    ("# T\n\nSmith et al. (2020) prove it. Then we stop.\n", "Smith et al. (2020) prove it."),
])
def test_the_hero_lead_is_the_whole_first_sentence_as_readable_html(readme: str, lead: str) -> None:
    """The README's link targets never reach the hero, code and formulas keep their contents, and abbreviations and initials do not end it."""
    assert landing_module._lead_paragraphs(readme) == ([lead] if lead else [])


def test_the_legends_count_what_the_scope_views_count(tmp_path: Path) -> None:
    """A legend counts what its scope's view counts.

    A leaf marked not ready that declares nothing yet is not one of the hero's
    targets, and a catalog is inventory rather than a target, but a scope
    counts both. A legend that left them out disagreed with the scope it explains.
    """
    project = _project(tmp_path)
    roadmap = project / "blueprint/roadmap"
    write_annotated(
        roadmap / "later.md",
        "---\nnot_ready: true\n---\n\n# Later\n\nA result still to be decomposed.\n",
    )
    sources = project / "blueprint/sources"
    sources.mkdir()
    (sources / "catalog.md").write_text("# Project.Basic declarations\n", encoding="utf-8")
    ledger = "## Sources\n\n- [Declaration ledger](../sources/catalog.md)\n"
    write_annotated(
        roadmap / "checked.md",
        "---\ncatalog: module\nlean: Project.Base\nstatement: formalized\n"
        "proof: formalized\n---\n\n# Checked module\n\n" + ledger,
    )
    write_annotated(
        roadmap / "pending.md",
        "---\ncatalog: module\n---\n\n# Pending module\n\n" + ledger,
    )
    coverage = project / "blueprint/coverage/README.md"
    coverage.write_text(
        coverage.read_text(encoding="utf-8")
        + "| Existing modules | INVENTORIED | [Checked](../roadmap/checked.md), [Pending](../roadmap/pending.md) |\n",
        encoding="utf-8",
    )
    out = tmp_path / "out"

    render_site(project / "blueprint", out, lean_root=project)

    graph = load_graph(project / "blueprint")
    assert project_view(graph, derive(graph)).nodes[0].status_counts == (
        ("fully_proved", 2),
        ("not_ready", 1),
        ("inventory_checked", 1),
        ("inventory_pending", 1),
    )
    rows = [
        f'<span class="bp-swatch bp-swatch-{key}"></span>'
        f'<span class="bp-legend-label">{label}</span>'
        '<span class="bp-legend-count">1</span>'
        for key, label in (
            ("not_ready", "not ready"),
            ("inventory_checked", "inventory checked"),
            ("inventory_pending", "inventory pending"),
        )
    ]
    overview = (out / "README.md").read_text(encoding="utf-8")
    assert '<p class="bp-hero-status">Every statement is fully proved.</p>' in overview
    # Compatibility entrances have no second legend/body. The standalone API
    # still explains the exact scope-target and inventory counts without JS.
    standalone = tmp_path / "standalone"
    graph_pages.write_graph_pages(graph, derive(graph), standalone, node_links=lambda _page, _ids: {})
    for legend in (
        (standalone / "dependencies.md").read_text(encoding="utf-8"),
        (standalone / "dependencies/chapters/roadmap.md").read_text(encoding="utf-8"),
    ):
        assert all(row in legend for row in rows)
        assert "it records inspection, not a mathematical proof." in legend


def test_the_summary_lists_the_book_and_never_the_project_views(tmp_path: Path) -> None:
    _render(tmp_path)
    summary = (tmp_path / "out/SUMMARY.md").read_text(encoding="utf-8")
    assert "- Mathematics\n" in summary
    assert "[Roadmap](wiki/README.md)" in summary
    assert "- Book\n" not in summary and "- Graph\n" not in summary
    assert "[Dependency explorer](dependencies.md)" not in summary
    assert "Full dependency graph" not in summary
    # Compatibility routes do not create a second navigation tree.
    assert "dependencies/full.md" not in summary


def test_links_naming_a_node_file_follow_it_onto_the_chapter(tmp_path: Path) -> None:
    """A node stops being a page once its chapter absorbs it, so links move.

    Checked from the coverage page because the landing page no longer prints
    the authored body; the rewrite itself is the same code path either way.
    """
    project = _project(tmp_path)
    coverage = project / "blueprint" / "coverage"
    (coverage / "README.md").write_text(
        "# Coverage\n\n| Area | Coverage | Evidence |\n| --- | --- | --- |\n"
        "| Top | MAPPED | In scope: [Top](../roadmap/top.md). |\n",
        encoding="utf-8",
    )
    render_site(project / "blueprint", tmp_path / "out", lean_root=project)

    published = (tmp_path / "out/coverage/README.md").read_text(encoding="utf-8")
    assert "[Top](../wiki/README.md#top)" in published


def test_the_book_nav_nests_each_page_under_its_folder_whatever_the_book_order(tmp_path: Path) -> None:
    """A landing page that links a deep page first, and a chapter that links
    a sibling chapter first, move neither: the book walks the containment
    tree, so each page comes after its chapter. Each page nests under the
    nearest chapter above it, a page beside a chapter's README under that one,
    and siblings keep the book order."""
    from mkdocs_literate_nav import parser

    project = _project(tmp_path)
    blueprint = project / "blueprint"
    (blueprint / "README.md").write_text(
        "---\nkind: blueprint\n---\n\n# Overview\n\n"
        "- [Local degree](roadmap/homology/computations/local-degree/README.md)\n- [Roadmap](roadmap/README.md)\n",
        encoding="utf-8",
    )
    roadmap = blueprint / "roadmap"
    roadmap_readme = roadmap / "README.md"
    roadmap_readme.write_text(
        roadmap_readme.read_text(encoding="utf-8")
        + "\n## Chapters\n\n- [Homology](homology/README.md)\n- [Cohomology](cohomology/README.md)\n",
        encoding="utf-8",
    )
    (roadmap / "homology").mkdir()
    # Homology links Cohomology first, but Cohomology belongs to the roadmap, so it reads after Notes.
    (roadmap / "homology/README.md").write_text(
        "---\n---\n\n# Homology\n\n- [Cohomology](../cohomology/README.md)\n"
        "- [Local degree](computations/local-degree/README.md)\n- [Notes](notes.md)\n",
        encoding="utf-8",
    )
    (roadmap / "homology/notes.md").write_text("---\n---\n\n# Notes\n\nA narrative page.\n", encoding="utf-8")
    (roadmap / "homology/computations/local-degree").mkdir(parents=True)
    (roadmap / "homology/computations/local-degree/README.md").write_text(
        "---\n---\n\n# Local degree\n", encoding="utf-8"
    )
    (roadmap / "cohomology").mkdir()
    (roadmap / "cohomology/README.md").write_text("---\n---\n\n# Cohomology\n", encoding="utf-8")

    render_site(blueprint, tmp_path / "out", lean_root=project)

    nav = (tmp_path / "out/SUMMARY.md").read_text(encoding="utf-8")
    book = [line for line in nav.splitlines() if line.startswith("    ")]
    assert book[:5] == [
        "    - [Roadmap](wiki/README.md)",
        "        - [Homology](wiki/homology/README.md)",
        "            - [Local degree](wiki/homology/computations/local-degree/README.md)",
        "            - [Notes](wiki/homology/notes.md)",
        "        - [Cohomology](wiki/cohomology/README.md)",
    ]

    class Globber:
        def __call__(self, *args: object, **kwargs: object) -> list:
            return []

        def find_index(self, *args: object, **kwargs: object) -> None:
            return None

        def isdir(self, *args: object, **kwargs: object) -> bool:
            return False

        def glob(self, *args: object, **kwargs: object) -> list:
            return []

    # MkDocs reads the nav through literate-nav, which refuses a skipped level.
    parsed = parser.NavParser(lambda folder: ("SUMMARY.md", nav) if folder in (".", "") else None, Globber())
    (section,) = parsed.markdown_to_nav()[1].values()
    assert section[0]["Roadmap"][0] == "wiki/README.md"


@pytest.mark.parametrize(
    ("title", "label"),
    [
        ("Source coverage", "Source coverage"),
        ("![Coverage](banner.png)", "Coverage"),
        # Bare in a list item, this would read as a nested list.
        ("1\\. Coverage", "1. Coverage"),
        # The nav reads the label as Markdown, so marks the reader sees stay marks.
        ("Coverage \\*draft\\*", "Coverage &#42;draft&#42;"),
    ],
)
def test_coverage_is_reachable_once_the_landing_page_stops_listing_it(
    tmp_path: Path, title: str, label: str
) -> None:
    """Dropping the authored body must not strand the coverage contract.

    It is not a chapter, so it needs explicit routes from both the hero's scope
    summary and the generated Book navigation. The nav lists it last inside the
    book, named by its title, or "Coverage" when the title shows no text.
    """
    project = _project(tmp_path)
    coverage = project / "blueprint" / "coverage"
    (coverage / "README.md").write_text(
        f"# {title}\n\n| Area | Coverage | Evidence |\n| --- | --- | --- |\n"
        "| Project scope | MAPPED | What counts. |\n",
        encoding="utf-8",
    )

    render_site(project / "blueprint", tmp_path / "out", lean_root=project)

    nav = (tmp_path / "out/SUMMARY.md").read_text(encoding="utf-8")
    overview = (tmp_path / "out/README.md").read_text(encoding="utf-8")
    # Inside the book's root, not beside it: navigation.indexes would make a
    # README right under Mathematics the page the Mathematics heading opens,
    # and a section of its own has an empty pane on a narrow screen.
    assert nav.endswith(f"\n    - [Roadmap](wiki/README.md)\n        - [{label}](coverage/README.md)\n")
    assert 'href="coverage/index.html"' in overview


def test_the_coverage_nav_entry_takes_the_title_the_page_shows(tmp_path: Path) -> None:
    """An autolink makes render parse the page's Markdown, which leaves no H1
    line to read, so the entry takes its name from the page's title header."""
    project = _project(tmp_path)
    (project / "blueprint/coverage/README.md").write_text(
        "# Coverage contract {#scope}\n\n| Area | Coverage | Evidence |\n| --- | --- | --- |\n"
        "| Project scope | MAPPED | Mapped at <https://example.test/notes>. |\n",
        encoding="utf-8",
    )

    render_site(project / "blueprint", tmp_path / "out", lean_root=project)

    nav = (tmp_path / "out/SUMMARY.md").read_text(encoding="utf-8")
    assert nav.endswith("        - [Coverage contract](coverage/README.md)\n")


@pytest.mark.parametrize(
    ("files", "entries"),
    [
        (
            {"README.md": "# Reading list\n", "paper.md": "# Paper\n", "sub/README.md": "# Sub\n", "sub/x.md": "# X\n"},
            [
                "        - [Reading list](sources/README.md)",
                "            - [Paper](sources/paper.md)",
                "            - [Sub](sources/sub/README.md)",
                "                - [X](sources/sub/x.md)",
            ],
        ),
        (
            {"paper.md": "# Paper\n", "sub/README.md": "Notes with no title.\n"},
            [
                "        - Sources",
                "            - [Paper](sources/paper.md)",
                "            - sub",
                "                - [sub](sources/sub/README.md)",
            ],
        ),
        ({"scan.pdf": "%PDF-1.4\n"}, []),
    ],
    ids=["readme", "no-readme", "no-notes"],
)
def test_the_source_notes_follow_coverage_in_the_nav(tmp_path: Path, files: dict[str, str], entries: list[str]) -> None:
    """Sources sits after Coverage, at its depth, so Mathematics still opens
    the book (#593). The folder's README heads the notes, as a chapter's heads
    its pages; without one, a README alone in a subfolder gets a heading of its
    own, since navigation.indexes would make it the page Sources opens."""
    project = _project(tmp_path)
    for name, text in files.items():
        (project / "blueprint/sources" / name).parent.mkdir(parents=True, exist_ok=True)
        (project / "blueprint/sources" / name).write_text(text, encoding="utf-8")

    render_site(project / "blueprint", tmp_path / "out", lean_root=project)

    nav = (tmp_path / "out/SUMMARY.md").read_text(encoding="utf-8")
    assert nav.endswith("\n".join(["        - [Coverage](coverage/README.md)", *entries]) + "\n")


def _literate_nav(nav: str) -> list:
    """*nav* as MkDocs reads it, through literate-nav, which raises on a line it cannot read."""
    from mkdocs_literate_nav import parser

    nothing = SimpleNamespace(find_index=lambda *_: None, isdir=lambda *_: False, glob=lambda *_: [])
    return parser.NavParser(lambda folder: ("SUMMARY.md", nav) if folder in (".", "") else None, nothing).markdown_to_nav()


def test_the_source_nav_reads_for_any_note_name(tmp_path: Path) -> None:
    """A path with a parenthesis is bracketed, as a moved link is. Under a
    Sources heading with no page, a README or index page gets a heading of its
    own, whose title starts with no list marker, or literate-nav could not read
    it and navigation.indexes would make the page the one Sources opens."""
    project = _project(tmp_path)
    sources = project / "blueprint/sources"
    for name, text in {
        "a(b.md": "# A\n",
        "ch/README.md": "# 1. Background\n",
        "2. Part/README.md": "No title.\n",
        "index.md": "# Index of notes\n",
    }.items():
        (sources / name).parent.mkdir(parents=True, exist_ok=True)
        (sources / name).write_text(text, encoding="utf-8")

    render_site(project / "blueprint", tmp_path / "out", lean_root=project)

    nav = (tmp_path / "out/SUMMARY.md").read_text(encoding="utf-8")
    assert nav.endswith(
        "\n".join(
            [
                "        - Sources",
                "            - 2&#46; Part",
                "                - [2. Part](<sources/2. Part/README.md>)",
                "            - [A](<sources/a(b.md>)",
                "            - 1&#46; Background",
                "                - [1. Background](sources/ch/README.md)",
                "            - Index of notes",
                "                - [Index of notes](sources/index.md)",
            ]
        )
        + "\n"
    )
    (book,) = _literate_nav(nav)[1]["Mathematics"]
    assert book["Roadmap"][-1] == {
        "Sources": [
            {"2&#46; Part": [{"2. Part": "sources/2. Part/README.md"}]},
            {"A": "sources/a(b.md"},
            {"1&#46; Background": [{"1. Background": "sources/ch/README.md"}]},
            {"Index of notes": [{"Index of notes": "sources/index.md"}]},
        ]
    }


def test_a_file_of_a_type_the_site_leaves_out_is_linked_at_the_commit_under_sources(tmp_path: Path) -> None:
    """Once the commit is verified, every file under sources/ but a note or an
    image is linked there (#593), one of a type the site leaves out too, so a
    link to it keeps its target and render has nothing to warn about the file;
    a note's image of one keeps its text, with a warning. Without the commit
    the site leaves such a file out, as anywhere else."""
    project = _with_source_notes(tmp_path)
    sources = project / "blueprint/sources"
    (sources / "scan.djvu").write_bytes(b"AT&TFORM")
    (sources / "diagram.svg").write_text("<svg/>\n", encoding="utf-8")
    _edit(sources / "paper.md", "Transcribed statements from the paper.", "The [scan](scan.djvu) and ![the diagram](diagram.svg).")
    ref = _commit_project(project)

    report = render_site(project / "blueprint", tmp_path / "out", lean_root=project, repository_url=_REPOSITORY, ref=ref)
    local = render_site(project / "blueprint", tmp_path / "local", lean_root=project)

    note = (tmp_path / "out/sources/paper.md").read_text(encoding="utf-8")
    assert f"The [scan]({_REPOSITORY}/blob/{ref}/blueprint/sources/scan.djvu) and the diagram." in note
    assert [warning for warning in report.warnings if "sources/" in warning] == [
        "sources/paper.md: shows 'diagram.svg', which the site links in the repository rather than copying, so it "
        "keeps only the image's text"
    ]
    assert "The scan and the diagram." in (tmp_path / "local/sources/paper.md").read_text(encoding="utf-8")
    assert sorted(warning.partition(":")[0] for warning in local.warnings if "the site leaves out" in warning) == [
        "sources/diagram.svg",
        "sources/scan.djvu",
    ]


@pytest.mark.parametrize("verified", [True, False], ids=["commit", "local"])
def test_a_sources_folder_that_says_published_false_stays_off_the_site(tmp_path: Path, verified: bool) -> None:
    """``published: false`` in the README of a folder below sources/ keeps the
    folder off the site, with or without a verified commit, and a link into
    it keeps only its text, with the warning check gives too (#593).
    sources/README.md unpublishes nothing, as roadmap/README.md does not."""
    project = _with_source_notes(tmp_path)
    blueprint = project / "blueprint"
    (blueprint / "sources/README.md").write_text("---\npublished: false\n---\n\n# Reading list\n", encoding="utf-8")
    (blueprint / "sources/drafts").mkdir()
    (blueprint / "sources/drafts/README.md").write_text("---\npublished: false\n---\n\n# Drafts\n", encoding="utf-8")
    (blueprint / "sources/drafts/idea.md").write_text("# Idea\n", encoding="utf-8")
    _edit(blueprint / "sources/paper.md", "Transcribed statements from the paper.", "See [the idea](drafts/idea.md).")
    links = {"repository_url": _REPOSITORY, "ref": _commit_project(project)} if verified else {}

    report = render_site(blueprint, tmp_path / "out", lean_root=project, **links)

    out = tmp_path / "out"
    assert sorted(path.name for path in (out / "sources").iterdir()) == ["README.md", "paper.md"]
    assert "See the idea." in (out / "sources/paper.md").read_text(encoding="utf-8")
    assert "drafts" not in (out / "SUMMARY.md").read_text(encoding="utf-8")
    warning = (
        "sources/paper.md: links to 'drafts/idea.md', which is hidden or in a folder the site leaves out, so the site "
        "keeps only the link's text"
    )
    assert warning in report.warnings
    assert warning in render_module.publication_issues(load_graph(blueprint), blueprint)


@pytest.mark.parametrize(("folder", "left_out"), [("templates", True), ("Templates", False), ("notes/templates", False)])
def test_a_top_level_templates_folder_stays_off_the_site_as_mkdocs_leaves_it_out(
    tmp_path: Path, folder: str, left_out: bool
) -> None:
    """MkDocs leaves out a top-level templates/ folder, spelled so, where an
    Obsidian vault keeps its note templates, and builds any other. Render
    leaves out the same folder, as one inventory key and without a warning,
    and a link into it keeps only its text, with the warning check gives (#670)."""
    project = _project(tmp_path)
    blueprint = project / "blueprint"
    (blueprint / folder / "daily").mkdir(parents=True)
    (blueprint / folder / "daily/note.md").write_text("# Daily note\n", encoding="utf-8")
    (blueprint / "guide.md").write_text(f"# Guide\n\nStart from [the template]({folder}/daily/note.md).\n", encoding="utf-8")

    report = render_site(blueprint, tmp_path / "out", lean_root=project)

    out = tmp_path / "out"
    guide = (out / "guide.md").read_text(encoding="utf-8")
    inventory = json.loads((out / PUBLICATION_MANIFEST).read_text(encoding="utf-8"))["inventory"]
    named = [warning for warning in report.warnings if "templates" in warning.casefold()]
    checked = [issue for issue in render_module.publication_issues(load_graph(blueprint), blueprint)
               if "templates" in issue.casefold()]
    if not left_out:
        assert (out / folder / "daily/note.md").is_file()
        assert f"[the template]({folder}/daily/note.md)" in guide
        assert inventory["published"][f"{folder}/daily/note.md"] == f"{folder}/daily/note.html"
        assert "templates" not in inventory["omitted"]
        assert named == checked == []
        return
    assert not (out / folder).exists()
    assert "Start from the template." in guide
    assert inventory["omitted"]["templates"] == "mkdocs-excluded"
    assert not [key for key in (*inventory["published"], *inventory["omitted"]) if key.startswith("templates/")]
    warning = (
        "guide.md: links to 'templates/daily/note.md', which is hidden or in a folder the site leaves out, so the "
        "site keeps only the link's text"
    )
    # The folder itself gets no warning; the link into it does.
    assert named == checked == [warning]


@pytest.mark.parametrize("folder", [".private", "sources/drafts"], ids=["hidden", "unpublished"])
def test_a_reference_link_into_a_folder_the_site_leaves_out_keeps_only_its_text(tmp_path: Path, folder: str) -> None:
    """The definition goes, so each reference link and image that uses it keeps
    only its text, as an inline link does, rather than its brackets (#724)."""
    project = _project(tmp_path)
    blueprint = project / "blueprint"
    (blueprint / folder).mkdir(parents=True)
    if folder == "sources/drafts":
        (blueprint / folder / "README.md").write_text("---\npublished: false\n---\n\n# Drafts\n", encoding="utf-8")
    (blueprint / folder / "notes.md").write_text("# Notes\n", encoding="utf-8")
    (blueprint / folder / "figure.png").write_bytes(b"\x89PNG\r\n\x1a\n")
    (blueprint / "guide.md").write_text(
        f"# Guide\n\nSee [the notes][n], [n][], [n] and ![a figure][f], or [inline]({folder}/notes.md).\n\n"
        f"[n]: {folder}/notes.md\n[f]: {folder}/figure.png\n",
        encoding="utf-8",
    )

    report = render_site(blueprint, tmp_path / "out", lean_root=project)

    guide = (tmp_path / "out" / "guide.md").read_text(encoding="utf-8")
    assert "See the notes, n, n and a figure, or inline." in guide
    assert folder not in guide
    warning = (
        f"guide.md: links to '{folder}/notes.md', which is hidden or in a folder the site leaves out, so the site "
        "keeps only the link's text"
    )
    assert warning in report.warnings
    assert warning in render_module.publication_issues(load_graph(blueprint), blueprint)


def test_a_reference_link_to_a_file_off_the_site_keeps_only_its_text(tmp_path: Path) -> None:
    """Neither a file outside the blueprint nor atlas.json is on the site, so a
    reference link or image to one keeps only its text and its definition goes,
    as an inline link to one does; a strict build would fail on its target (#724)."""
    project = _project(tmp_path)
    blueprint = project / "blueprint"
    (project / "figure.png").write_bytes(b"\x89PNG\r\n\x1a\n")
    (blueprint / "atlas.json").write_text(
        json.dumps({"schema": "autoform-atlas/v1", "areas": {"Algebra": ["base"]}}), encoding="utf-8"
    )
    (blueprint / "guide.md").write_text(
        "# Guide\n\nSee [the code][code], [the atlas][atlas], ![a figure][figure] and ![another](../figure.png).\n\n"
        "[code]: ../Project/Basic.lean\n[atlas]: atlas.json\n[figure]: ../figure.png\n",
        encoding="utf-8",
    )

    render_site(blueprint, tmp_path / "out", lean_root=project)

    guide = (tmp_path / "out" / "guide.md").read_text(encoding="utf-8")
    assert "See the code, the atlas, a figure and another." in guide
    assert not [name for name in ("Basic.lean", "atlas.json", "figure.png") if name in guide]


@pytest.mark.parametrize(
    ("body", "kept"),
    [
        (
            "See [the notes][n] and ![a figure][f].\n\n[n]:\n  .private/notes.md\n[f]:\n  .private/figure.png\n",
            "See the notes and a figure.",
        ),
        ('See [the notes][n].\n\n[n]:\n  .private/notes.md\n  "Notes"\n', "See the notes."),
        (
            "See [the notes](\n.private/notes.md) and ![a figure](\n.private/figure.png).\n",
            "See the notes and a figure.",
        ),
        (
            "> See [the notes][n] and [again](\n> .private/notes.md).\n>\n> [n]:\n> .private/notes.md\n",
            "> See the notes and again.",
        ),
        ("See [the notes][n].\n\n- [n]:\n  .private/notes.md\n", "See the notes."),
    ],
    ids=["definitions", "titled", "inline", "quoted", "listed"],
)
def test_a_destination_on_the_line_after_its_label_is_left_out_too(tmp_path: Path, body: str, kept: str) -> None:
    """The site reads a definition's target, or an inline link's destination,
    that starts on the next line as one on the label's line, so render leaves
    the file out there too: a strict build would fail on its target."""
    project = _project(tmp_path)
    blueprint = project / "blueprint"
    (blueprint / ".private").mkdir()
    (blueprint / ".private" / "notes.md").write_text("# Notes\n", encoding="utf-8")
    (blueprint / ".private" / "figure.png").write_bytes(b"\x89PNG\r\n\x1a\n")
    (blueprint / "guide.md").write_text(f"# Guide\n\n{body}", encoding="utf-8")

    report = render_site(blueprint, tmp_path / "out", lean_root=project)

    guide = (tmp_path / "out" / "guide.md").read_text(encoding="utf-8")
    assert kept in guide
    assert ".private" not in guide
    warning = (
        "guide.md: links to '.private/notes.md', which is hidden or in a folder the site leaves out, so the site "
        "keeps only the link's text"
    )
    assert warning in report.warnings
    assert warning in render_module.publication_issues(load_graph(blueprint), blueprint)


def test_a_destination_on_the_line_after_its_label_moves_where_it_stands(tmp_path: Path) -> None:
    """A moved target stays on its line, after any quote marker, so every later
    line stays where it was written."""
    project = _project(tmp_path)
    blueprint = project / "blueprint"
    (blueprint / "guide.md").write_text(
        "# Guide\n\nSee [the base][b] and [base](\nroadmap/base.md).\n\n> See [base](\n> roadmap/base.md).\n\n"
        "[b]:\n  roadmap/base.md\n",
        encoding="utf-8",
    )

    render_site(blueprint, tmp_path / "out", lean_root=project)

    guide = (tmp_path / "out" / "guide.md").read_text(encoding="utf-8")
    assert (
        "See [the base][b] and [base](\nwiki/README.md#base).\n\n> See [base](\n> wiki/README.md#base).\n\n"
        "[b]:\n  wiki/README.md#base\n"
    ) in guide


@pytest.mark.parametrize("folder", ["sources", "roadmap", "templates"])
def test_coverage_evidence_in_an_unpublished_folder(tmp_path: Path, folder: str) -> None:
    """Below sources/, a decomposed area's evidence pointing into an
    unpublished folder keeps its text, with the warning check gives, as any
    link there does (#593), and so does evidence in templates/, which audit
    accepts (#670). Below roadmap/ it stops render, which names the folder as
    unpublished, as audit does, rather than the file as missing."""
    project = _project(tmp_path)
    blueprint = project / "blueprint"
    (blueprint / folder / "drafts").mkdir(parents=True)
    (blueprint / folder / "drafts/README.md").write_text("---\npublished: false\n---\n\n# Drafts\n", encoding="utf-8")
    (blueprint / folder / "drafts/idea.md").write_text("# Idea\n", encoding="utf-8")
    (blueprint / "coverage/README.md").write_text(
        "# Coverage\n\n| Area | Coverage | Evidence |\n| --- | --- | --- |\n"
        f"| Top | DECOMPOSED | [Top](../roadmap/top.md), from [the idea](../{folder}/drafts/idea.md). |\n",
        encoding="utf-8",
    )
    target = f"../{folder}/drafts/idea.md"

    if folder == "roadmap":
        with pytest.raises(PublicationError) as raised:
            render_site(blueprint, tmp_path / "out", lean_root=project)
        assert raised.value.issues == (
            f"coverage contract line 5: coverage link names an unpublished folder, which render omits: {target!r}",
        )
        return
    report = render_site(blueprint, tmp_path / "out", lean_root=project)

    assert "from the idea." in (tmp_path / "out/coverage/README.md").read_text(encoding="utf-8")
    warning = f"coverage/README.md: links to {target!r}, which is hidden or in a folder the site leaves out, so the site keeps only the link's text"
    assert warning in report.warnings
    assert warning in render_module.publication_issues(load_graph(blueprint), blueprint)


@pytest.mark.parametrize(
    ("target", "issue"),
    [
        ("../sources/drafts/idea.md#idea", None),
        ("../sources/drafts/gone.md", "coverage link does not resolve to a file: '../sources/drafts/gone.md'"),
        ("../sources/drafts/idea.md#gone", "coverage link fragment does not resolve: '../sources/drafts/idea.md#gone'"),
        (
            "../sources/drafts/nope/../idea.md",
            "coverage link does not resolve to a file: '../sources/drafts/nope/../idea.md'",
        ),
    ],
    ids=["a-heading-it-has", "a-missing-file", "a-missing-heading", "a-step-back-out-of-a-missing-folder"],
)
def test_coverage_evidence_in_an_unpublished_folder_below_sources_must_resolve(
    tmp_path: Path, target: str, issue: str | None
) -> None:
    """Render leaves the folder out of its copy, yet evidence there must name a
    file the folder holds, and a heading it has, as render required before
    such a folder stayed off the site, and as audit does."""
    project = _project(tmp_path)
    blueprint = project / "blueprint"
    (blueprint / "sources/drafts").mkdir(parents=True)
    (blueprint / "sources/drafts/README.md").write_text("---\npublished: false\n---\n\n# Drafts\n", encoding="utf-8")
    (blueprint / "sources/drafts/idea.md").write_text("# Idea\n", encoding="utf-8")
    (blueprint / "coverage/README.md").write_text(
        "# Coverage\n\n| Area | Coverage | Evidence |\n| --- | --- | --- |\n"
        f"| Top | DECOMPOSED | [Top](../roadmap/top.md), from [the idea]({target}). |\n",
        encoding="utf-8",
    )

    if issue is None:
        render_site(blueprint, tmp_path / "out", lean_root=project)
        assert "from the idea." in (tmp_path / "out/coverage/README.md").read_text(encoding="utf-8")
        return
    with pytest.raises(PublicationError) as raised:
        render_site(blueprint, tmp_path / "out", lean_root=project)
    assert raised.value.issues == (f"coverage contract line 5: {issue}",)


@pytest.mark.parametrize(
    ("readme", "issue"),
    [
        ("---\npublished: off\n---\n\n# Drafts\n", "sources/drafts/README.md:2: 'published' accepts only true or false"),
        ("---\npublished: false\n\n# Drafts\n", "sources/drafts/README.md: unterminated frontmatter"),
        ("published: false\n\n# Drafts\n", "sources/drafts/README.md: sets published outside its frontmatter"),
        (
            "---\ntitle: Drafts\n---\n\npublished: false\n",
            "sources/drafts/README.md: sets published outside its frontmatter",
        ),
        ("---\nPublished: false\n---\n\n# Drafts\n", "sources/drafts/README.md:2: unsupported frontmatter key 'Published'"),
        ("---\npublished: maybe\n---\n\n# Drafts\n", "sources/drafts/README.md:2: 'published' accepts only true or false"),
    ],
    ids=["value", "unterminated", "no-frontmatter", "after-another-key", "key-case", "maybe"],
)
def test_a_sources_readme_whose_published_setting_does_not_parse_is_warned_about(
    tmp_path: Path, readme: str, issue: str
) -> None:
    """Check's graph reads no source note, so render and check warn when a
    README below sources/ fails to keep its folder off the site."""
    project = _with_source_notes(tmp_path)
    blueprint = project / "blueprint"
    (blueprint / "sources/drafts").mkdir()
    (blueprint / "sources/drafts/README.md").write_text(readme, encoding="utf-8")
    (blueprint / "sources/drafts/idea.md").write_text("# Idea\n", encoding="utf-8")

    report = render_site(blueprint, tmp_path / "out", lean_root=project)

    assert (tmp_path / "out/sources/drafts/idea.md").is_file()
    warning = f"{issue}, so the site publishes the folder"
    assert warning in report.warnings
    assert warning in render_module.publication_issues(load_graph(blueprint), blueprint)


@pytest.mark.parametrize(
    ("name", "content", "published"),
    [
        ("sources/README.md", "---\npublished: false\n---\n\n# Kept\n", "the folder"),
        ("sources/README.md", "---\npublished: off\n---\n\n# Kept\n", "the folder"),
        ("sources/README.md", "---\npublish: false\n---\n\n# Kept\n", "the folder"),
        ("sources/README.md", "---\npublished: false # hide it\n---\n\n# Kept\n", "the folder"),
        ("sources/paper.md", "---\npublished: false\n---\n\n# Kept\n", "the note"),
        ("sources/book.markdown", "---\npublished: false\n---\n\n# Kept\n", "the note"),
        ("sources/drafts/readme.md", "published: false\n\n# Kept\n", "the folder"),
        ("sources/drafts/README.markdown", "---\npublished: false\n---\n\n# Kept\n", "the folder"),
        ("sources/paper.md", "---\npublished: off\n---\n\n# Kept\n", "the note"),
        ("sources/notes.md", "# Kept\n\npublished: no\n", None),
        ("sources/book.md", "---\npublished: 2012\n---\n\n# Kept\n", None),
        ("sources/paper.md", "---\npublished: true\n---\n\n# Kept\n", None),
        ("sources/README.md", "---\npublished: true\n---\n\n# Kept\n", None),
    ],
    ids=[
        "sources-readme",
        "sources-readme-value",
        "sources-readme-publish",
        "sources-readme-comment",
        "note",
        "markdown-suffix",
        "lower-case-readme",
        "readme-suffix",
        "note-value",
        "note-text",
        "note-year",
        "note-yes",
        "sources-readme-yes",
    ],
)
def test_published_where_it_takes_no_effect_below_sources_is_warned_about(
    tmp_path: Path, name: str, content: str, published: str | None
) -> None:
    """Only a README.md below sources/ keeps its folder off the site, so a no
    anywhere else there is warned about, whether or not it parses, as is a
    README's publish; a yes, which the site does anyway, a note's text and a
    year in its frontmatter are not."""
    project = _with_source_notes(tmp_path)
    blueprint = project / "blueprint"
    (blueprint / name).parent.mkdir(parents=True, exist_ok=True)
    (blueprint / name).write_text(content, encoding="utf-8")

    report = render_site(blueprint, tmp_path / "out", lean_root=project)

    assert (tmp_path / "out" / name).is_file()
    warnings = [
        f"{name}: published takes effect only in the README.md of a folder below sources/, so the site publishes "
        f"{published}"
    ] if published else []
    assert [warning for warning in report.warnings if "published takes effect" in warning] == warnings
    issues = render_module.publication_issues(load_graph(blueprint), blueprint)
    assert [issue for issue in issues if "published takes effect" in issue] == warnings


@pytest.mark.parametrize(
    ("name", "content"),
    [
        ("sources/drafts/README.md", "# Drafts\n\nPublished 2002 by Springer.\npublished: 2002 by Springer\n"),
        ("sources/drafts/README.md", "# Drafts\n\nTo keep it off the site:\n\n```yaml\npublished: false\n```\n"),
        ("sources/drafts/README.md", "# Drafts\n\n<!-- published: false -->\n"),
        ("sources/README.md", "---\npublished: 2024-05-01\n---\n\n# Sources\n"),
        ("sources/paper.md", "---\npublish: false\n---\n\n# Paper\n"),
    ],
    ids=["a-date-in-the-text", "a-code-example", "a-comment", "a-date-in-the-frontmatter", "obsidian-publish"],
)
def test_a_page_below_sources_that_only_mentions_published_is_not_warned_about(
    tmp_path: Path, name: str, content: str
) -> None:
    """Only a yes or a no reads as the setting where it takes no effect, or
    outside a folder README's frontmatter; a code example or a comment sets
    nothing, and a note's publish key belongs to other tools. None of these is
    warned about."""
    project = _with_source_notes(tmp_path)
    blueprint = project / "blueprint"
    (blueprint / name).parent.mkdir(parents=True, exist_ok=True)
    (blueprint / name).write_text(content, encoding="utf-8")

    report = render_site(blueprint, tmp_path / "out", lean_root=project)

    assert not [warning for warning in report.warnings if "publishes the" in warning]


def test_a_sources_folder_holding_only_an_ignored_unpublished_folder_keeps_the_source_links(tmp_path: Path) -> None:
    """The commit need not hold sources/ when all it holds is a folder that
    stays off the site and a hidden file, so an ignored private folder and an
    ignored .DS_Store there leave the Markdown source links on."""
    project = _project(tmp_path)
    (project / ".gitignore").write_text("blueprint/sources/private/\nblueprint/sources/.DS_Store\n", encoding="utf-8")
    ref = _commit_project(project)
    private = project / "blueprint/sources/private"
    private.mkdir(parents=True)
    (project / "blueprint/sources/.DS_Store").write_bytes(b"\0")
    (private / "README.md").write_text("---\npublished: false\n---\n\n# Private\n", encoding="utf-8")
    (private / "notes.md").write_text("# Notes\n", encoding="utf-8")

    report = render_site(project / "blueprint", tmp_path / "out", lean_root=project, repository_url=_REPOSITORY, ref=ref)

    assert not any("links were omitted" in warning for warning in report.warnings)
    assert not (tmp_path / "out/sources").exists()


def test_a_sources_folder_holding_only_a_committed_unpublished_folder_is_linked_at_the_commit(tmp_path: Path) -> None:
    """Nothing there is published or linked, but the commit holds sources/, so
    a link to the folder still names its tree there rather than a page the
    site lacks."""
    project = _project(tmp_path)
    private = project / "blueprint/sources/private"
    private.mkdir(parents=True)
    (private / "README.md").write_text("---\npublished: false\n---\n\n# Private\n", encoding="utf-8")
    (private / "notes.md").write_text("# Notes\n", encoding="utf-8")
    _edit(project / "blueprint/roadmap/README.md", "# Roadmap", "# Roadmap\n\nSee [the notes](../sources/).")
    ref = _commit_project(project)

    report = render_site(project / "blueprint", tmp_path / "out", lean_root=project, repository_url=_REPOSITORY, ref=ref)

    chapter = (tmp_path / "out/wiki/README.md").read_text(encoding="utf-8")
    assert f"[the notes]({_REPOSITORY}/tree/{ref}/blueprint/sources)" in chapter
    assert not any("links were omitted" in warning for warning in report.warnings)


def test_a_file_named_sources_leaves_the_source_links_on(tmp_path: Path) -> None:
    """Only a folder named sources/ holds notes, so the commit need not hold
    one when the blueprint has a file of that name."""
    project = _project(tmp_path)
    (project / "blueprint/sources").write_text("A stray file.\n", encoding="utf-8")
    ref = _commit_project(project)

    report = render_site(project / "blueprint", tmp_path / "out", lean_root=project, repository_url=_REPOSITORY, ref=ref)

    assert not any("links were omitted" in warning for warning in report.warnings)
    assert f"/blob/{ref}/Project/Basic.lean" in (tmp_path / "out/wiki/README.md").read_text(encoding="utf-8")


def test_the_source_nav_leaves_out_a_path_no_link_can_name(tmp_path: Path) -> None:
    """literate-nav reads an entry as a Markdown link, which carries no <, >
    or backtick in its path, so such a note stays out of the Sources entry,
    with a warning, rather than failing the strict build. It is still a page."""
    project = _with_source_notes(tmp_path)
    for name in ("x <y.md", "`a`.md"):
        (project / "blueprint/sources" / name).write_text("# Odd\n", encoding="utf-8")

    report = render_site(project / "blueprint", tmp_path / "out", lean_root=project)

    nav = (tmp_path / "out/SUMMARY.md").read_text(encoding="utf-8")
    assert nav.endswith("        - Sources\n            - [Paper](sources/paper.md)\n")
    assert (tmp_path / "out/sources/x <y.md").is_file()
    assert [warning for warning in report.warnings if "nav cannot name" in warning] == [
        f"sources/{name}: the nav cannot name a path that holds <, > or a backtick, so the Sources entry leaves it "
        "out; rename it to list it"
        for name in ("`a`.md", "x <y.md")
    ]


def test_a_notes_image_of_a_file_the_site_links_in_the_repository_keeps_its_text(tmp_path: Path) -> None:
    """A page cannot show a scan or a hidden file from the repository, so once
    the commit is verified a note's image of one keeps its text, with a
    warning, rather than pointing at a file the site never copied."""
    project = _with_source_notes(tmp_path)
    sources = project / "blueprint/sources"
    (sources / "scan.pdf").write_bytes(b"%PDF-1.4\n")
    (sources / "figure.png").write_bytes(b"\x89PNG\r\n\x1a\n")
    (sources / ".figures").mkdir()
    (sources / ".figures/h.png").write_bytes(b"\x89PNG\r\n\x1a\n")
    _edit(
        sources / "paper.md",
        "Transcribed statements from the paper.",
        "![The scan](scan.pdf) ![A hidden figure](.figures/h.png) ![A figure](figure.png) [The scan](scan.pdf)",
    )
    ref = _commit_project(project)

    report = render_site(project / "blueprint", tmp_path / "out", lean_root=project, repository_url=_REPOSITORY, ref=ref)

    note = (tmp_path / "out/sources/paper.md").read_text(encoding="utf-8")
    assert f"The scan A hidden figure ![A figure](figure.png) [The scan]({_REPOSITORY}/blob/{ref}/blueprint/sources/scan.pdf)" in note
    assert [warning for warning in report.warnings if "shows" in warning] == [
        f"sources/paper.md: shows {target!r}, which the site links in the repository rather than copying, so it "
        "keeps only the image's text"
        for target in ("scan.pdf", ".figures/h.png")
    ]


def test_a_notes_reference_image_of_a_file_the_site_links_in_the_repository_keeps_its_text(tmp_path: Path) -> None:
    """A reference image takes its target from a definition, so it keeps its
    text, with a warning, as an inline one does, whichever of the three forms
    it takes; the definition stays, linked in the repository, for a link that
    shares it."""
    project = _with_source_notes(tmp_path)
    sources = project / "blueprint/sources"
    (sources / "scan.pdf").write_bytes(b"%PDF-1.4\n")
    (sources / "figure.png").write_bytes(b"\x89PNG\r\n\x1a\n")
    _edit(
        sources / "paper.md",
        "Transcribed statements from the paper.",
        "![The scan][s] ![Scan][] ![scan] [the scan][s] ![A figure][f]\n\n[s]: scan.pdf\n[scan]: scan.pdf\n[f]: figure.png",
    )
    ref = _commit_project(project)

    report = render_site(project / "blueprint", tmp_path / "out", lean_root=project, repository_url=_REPOSITORY, ref=ref)

    note = (tmp_path / "out/sources/paper.md").read_text(encoding="utf-8")
    scan = f"{_REPOSITORY}/blob/{ref}/blueprint/sources/scan.pdf"
    assert f"The scan Scan scan [the scan][s] ![A figure][f]\n\n[s]: {scan}\n[scan]: {scan}\n[f]: figure.png" in note
    assert [warning for warning in report.warnings if "shows" in warning] == [
        "sources/paper.md: shows 'scan.pdf', which the site links in the repository rather than copying, so it "
        "keeps only the image's text"
    ]


@pytest.mark.parametrize(
    ("body", "kept", "shown"),
    [
        ("[![Diagram][d]][d]", "[Diagram][d]", "diagram.svg"),
        ("[![Diagram][d]](diagram.svg)", "[Diagram]({repository}/diagram.svg)", "diagram.svg"),
        ("[![Diagram][d]][nope]", "[Diagram][nope]", "diagram.svg"),
        ("[see ![d]] here", "[see d] here", "diagram.svg"),
        ("[![p. 12][d]][d] [![p. 13][d]][d]", "[p. 12][d] [p. 13][d]", "diagram.svg"),
        ("See [![Figure 1][d]](paper.md) and\n![Figure 2][d] in the scan.", "See [Figure 1](paper.md) and\nFigure 2 in the scan.", "diagram.svg"),
        ("![Figure 1][] [Lemma 3][] shows it.", "Figure 1[] [Lemma 3][] shows it.", "diagram.svg"),
        ("> ![The\n> diagram][]", "> The\n> diagram", "diagram.svg"),
        ("> ![Diagram]\n> [d]", "> Diagram\n", "diagram.svg"),
        ("![Diagram][t]", "Diagram\n", "diagram.svg"),
        ("See ![Diagram][m] here.\n[m]:\tdiagram.svg", "See Diagram here.", "diagram.svg"),
        ("![Copy][c]", "Copy\n", "<diagram copy.svg>"),
        ("## Figures\n[h]: <diagram copy.svg>\n\n![Copy][h]", "Copy\n", "<diagram copy.svg>"),
        ("![Copy][w]\n\n[w]: <diagram copy.svg>\nsays which copy.", "Copy\n", "<diagram copy.svg>"),
        ("![Quoted][q] here\n\n> [q]: diagram.svg", "Quoted here", "diagram.svg"),
        ("![Listed][l] here\n\n- [l]: diagram.svg", "Listed here", "diagram.svg"),
        ("![Listed][l] here\n\n- [l]: diagram.svg\n  carried on", "Listed here", "diagram.svg"),
        ("![Listed][l] here\n\n- > [l]: diagram.svg", "Listed here", "diagram.svg"),
        ("![Quoted][q] here\n\n>\t[q]: diagram.svg", "Quoted here", "diagram.svg"),
        ("![Copy][x]\n\nSome text\n[x]: <./diagram copy.svg>", "![Copy][x]", None),
        ("![Quoted][q] here\n\n> [q]:\tdiagram.svg", "Quoted here", "diagram.svg"),
        ("![#3 diagram][d]", "\\#3 diagram\n", "diagram.svg"),
        ("![ > 1. diagram](diagram.svg)", " \\> 1. diagram\n", "diagram.svg"),
        ("![A][d](paper.md)", "![A][d](paper.md)", None),
    ],
    ids=[
        "in-a-reference-link",
        "in-an-inline-link",
        "in-brackets-no-reference-reads",
        "in-brackets-no-shortcut-reads",
        "gallery",
        "in-a-link-then-alone",
        "shortcut-beside-a-reference-link",
        "quoted-label-wraps",
        "quoted-label-on-the-next-line",
        "tab",
        "tab-in-a-paragraph",
        "angle-brackets-and-a-space",
        "definition-under-a-heading",
        "definition-opening-a-paragraph",
        "definition-in-a-quote",
        "definition-in-a-list-item",
        "definition-in-a-list-item-carried-on",
        "definition-in-a-quote-in-a-list-item",
        "definition-after-a-quote-marker-and-a-tab",
        "definition-carrying-on-a-paragraph",
        "definition-in-a-quote-with-a-tab",
        "hash",
        "inline-quote-marker",
        "second-label-is-a-link",
    ],
)
def test_a_reference_image_of_a_file_the_site_links_in_the_repository_keeps_its_text_where_the_site_reads_it(
    tmp_path: Path, body: str, kept: str, shown: str | None
) -> None:
    """The site reads an image in a link's text, in brackets a link pass
    skipped, in a label a quote wraps, and through a definition with a tab, in
    a quote or one the rewrite makes readable, so each keeps its text, with a
    warning, every one of several in a block; a kept text that starts like
    block markup is escaped. A second label that opens a link is read as one
    first, so only the first label can still be an image."""
    project = _with_source_notes(tmp_path)
    sources = project / "blueprint/sources"
    for name in ("diagram.svg", "diagram copy.svg"):
        (sources / name).write_text("<svg/>\n", encoding="utf-8")
    definitions = (
        "[d]: diagram.svg\n[the diagram]: diagram.svg\n[t]:\tdiagram.svg\n[c]: <diagram copy.svg>\n"
        "[figure 1]: diagram.svg\n[lemma 3]: paper.md"
    )
    _edit(sources / "paper.md", "Transcribed statements from the paper.", f"{body}\n\n{definitions}")
    ref = _commit_project(project)

    report = render_site(project / "blueprint", tmp_path / "out", lean_root=project, repository_url=_REPOSITORY, ref=ref)

    note = (tmp_path / "out/sources/paper.md").read_text(encoding="utf-8")
    assert kept.format(repository=f"{_REPOSITORY}/blob/{ref}/blueprint/sources") in note
    assert [warning for warning in report.warnings if "shows" in warning] == [
        f"sources/paper.md: shows {target!r}, which the site links in the repository rather than copying, so it "
        "keeps only the image's text"
        for target in [shown] if target
    ]


def test_a_page_of_deeply_nested_links_renders_at_a_verified_commit(tmp_path: Path) -> None:
    """Images are read in each link's text without recursion, so links nested
    a thousand deep render beside a definition, as they did before."""
    project = _project(tmp_path)
    nested = "[" * 1000 + "x" + "](base.md)" * 1000
    _edit(project / "blueprint/roadmap/README.md", "# Roadmap", f"# Roadmap\n\n{nested}\n\n[d]: base.md")
    ref = _commit_project(project)

    render_site(project / "blueprint", tmp_path / "out", lean_root=project, repository_url=_REPOSITORY, ref=ref)

    assert "x" in (tmp_path / "out/wiki/README.md").read_text(encoding="utf-8")


def test_a_reference_image_takes_the_last_definition_of_its_label(tmp_path: Path) -> None:
    """The site reads the last of two definitions of a label, so an image of a
    published figure stays, though the first one names a scan."""
    project = _with_source_notes(tmp_path)
    sources = project / "blueprint/sources"
    (sources / "scan.pdf").write_bytes(b"%PDF-1.4\n")
    (sources / "figure.png").write_bytes(b"\x89PNG\r\n\x1a\n")
    _edit(
        sources / "paper.md",
        "Transcribed statements from the paper.",
        "![A figure][f]\n\n[f]: scan.pdf\n[f]:\tfigure.png",
    )
    ref = _commit_project(project)

    report = render_site(project / "blueprint", tmp_path / "out", lean_root=project, repository_url=_REPOSITORY, ref=ref)

    assert "![A figure][f]" in (tmp_path / "out/sources/paper.md").read_text(encoding="utf-8")
    assert not [warning for warning in report.warnings if "shows" in warning]


def test_a_source_note_holding_markup_keeps_its_heading_ids(tmp_path: Path) -> None:
    """Links into a note name its headings' ids. A note holding a `<` is
    converted to HTML whole, and the site still gives its headings their ids,
    a repeated one with a suffix, and the Cited by section follows them (#593)."""
    project = _with_source_notes(tmp_path)
    (project / "blueprint/sources/paper.md").write_text(
        "# Paper\n\n## Lemma 3\n\nWhen $a < b$, the map is open.\n\n## Lemma 3\n\nAgain.\n", encoding="utf-8"
    )
    ref = _commit_project(project)

    render_site(project / "blueprint", tmp_path / "out", lean_root=project, repository_url=_REPOSITORY, ref=ref)

    body = (tmp_path / "out/sources/paper.md").read_text(encoding="utf-8").split("---\n", 2)[2]
    tree = html5lib.parse(site_converter().convert(body), treebuilder="etree", namespaceHTMLElements=False)
    assert [el.get("id") for el in tree.iter() if el.tag == "h2"] == ["lemma-3", "lemma-3_1", "cited-by"]


def test_the_coverage_page_shows_its_contract_as_the_coverage_view(tmp_path: Path) -> None:
    """Each disposition gets a heading with its count, and each row its area
    and evidence where the table stood, in the author's order. A DECOMPOSED
    row also lists the statements it reaches, once each and in book order, in
    place of evidence that is only links straight to them; an image, a mark,
    another link, a link to a chapter or a fragment keeps the evidence."""
    project = _project(tmp_path)
    (project / "blueprint/coverage/README.md").write_text(
        "# Coverage\n\nWhat the project covers.\n\n"
        "| Area | Coverage | Evidence |\n| --- | --- | --- |\n"
        "| **Preamble** | OUT | Not a target |\n"
        "| Results (Ch. 1) | DECOMPOSED | [Top](../roadmap/top.md) and [Base](../roadmap/base.md) |\n"
        "| Base alone | DECOMPOSED | [Base](../roadmap/base.md) is the base object |\n"
        "| Top only | DECOMPOSED | [Top](../roadmap/top.md) |\n"
        "| Scanned | DECOMPOSED | [Base](../roadmap/base.md) ![scan](https://example.test/scan.png) |\n"
        "| Noted | DECOMPOSED | [Top](../roadmap/top.md) and [notes](https://example.test/notes) |\n"
        "| Section | DECOMPOSED | [Results](../roadmap/README.md#results) |\n"
        "| Chapter | DECOMPOSED | [Roadmap](../roadmap/README.md) |\n"
        "| Part | DECOMPOSED | [Top](../roadmap/top.md#top) |\n"
        "| Twice | DECOMPOSED | [Top](../roadmap/top.md), [the main result](../roadmap/top.md) |\n"
        "| Both ways | DECOMPOSED | [Roadmap](../roadmap/README.md) and [Top](../roadmap/top.md) |\n"
        "| Marked | DECOMPOSED | [Top](../roadmap/top.md)* |\n"
        "| Later | DEFERRED | [Top](../roadmap/top.md) and [Base](../roadmap/base.md) |\n"
        "\n## After\n\n| x | y |\n| - | - |\n| 1 | 2 |\n",
        encoding="utf-8",
    )

    report = render_site(project / "blueprint", tmp_path / "out", lean_root=project)

    page = (tmp_path / "out/coverage/README.md").read_text(encoding="utf-8")
    assert "| Area | Coverage | Evidence |" not in page
    base = '<a class="bp-ref bp-ref-fully_proved" href="../wiki/index.html#base">Base</a>'
    top = '<a class="bp-ref bp-ref-fully_proved" href="../wiki/index.html#top">Top</a>'
    both = (
        '<details class="bp-dependencies" data-search-exclude><summary>2 statements · 2 fully proved</summary>'
        f'<div class="bp-dependency-body">{base} <span class="bp-ref-sep">·</span> {top}</div></details>'
    )

    def one(reference: str) -> str:
        return (
            '<details class="bp-dependencies" data-search-exclude open><summary>1 statement · 1 fully proved</summary>'
            f'<div class="bp-dependency-body">{reference}</div></details>'
        )

    def row(area: str, evidence: str | None = None) -> str:
        return f'<p markdown="span"><strong>{area}</strong></p>' + (
            "" if evidence is None else f'\n\n<p markdown="span">{evidence}</p>'
        )

    order = [
        "What the project covers.\n",
        "\n## Decomposed (11) {#coverage-decomposed}\n",
        f"{row('Results (Ch. 1)')}\n\n{both}\n\n",
        f"{row('Base alone', '[Base](../wiki/README.md#base) is the base object')}\n\n{one(base)}\n\n",
        f"{row('Top only')}\n\n{one(top)}\n\n",
        f"{row('Scanned', '[Base](../wiki/README.md#base) ![scan](https://example.test/scan.png)')}\n\n{one(base)}",
        f"{row('Noted', '[Top](../wiki/README.md#top) and [notes](https://example.test/notes)')}\n\n{one(top)}",
        f"{row('Section', '[Results](../wiki/README.md#results)')}\n\n{both}\n\n",
        f"{row('Chapter', '[Roadmap](../wiki/README.md)')}\n\n{both}\n\n",
        f"{row('Part', '[Top](../wiki/README.md#top)')}\n\n{one(top)}\n\n",
        f"{row('Twice')}\n\n{one(top)}\n\n",
        f"{row('Both ways', '[Roadmap](../wiki/README.md) and [Top](../wiki/README.md#top)')}\n\n{both}\n\n",
        f"{row('Marked', '[Top](../wiki/README.md#top)*')}\n\n{one(top)}\n\n",
        "\n## Deferred (1) {#coverage-deferred}\n",
        f"{row('Later', '[Top](../wiki/README.md#top) and [Base](../wiki/README.md#base)')}\n",
        "\n## Out of scope (1) {#coverage-out}\n",
        f"{row('**Preamble**', 'Not a target')}\n",
        "\n## After\n\n| x | y |\n| - | - |\n| 1 | 2 |\n",
    ]
    for part in order:
        assert page.count(part) == 1, part
    assert [page.index(part) for part in order] == sorted(page.index(part) for part in order)
    assert not [warning for warning in report.warnings if "coverage" in warning]


def test_coverage_cells_are_read_as_the_table_read_them(tmp_path: Path) -> None:
    """Out of the table, an area and its evidence still read as the cells
    did: a "$" or "*" in one does not pair with one in the other."""
    project = _project(tmp_path)
    (project / "blueprint/coverage/README.md").write_text(
        "# Coverage\n\n| Area | Coverage | Evidence |\n| --- | --- | --- |\n"
        "| Sums over primes $p | OUT | Bounds ($\\pi(x)$ estimates) |\n"
        "| Starred exercises (I.3.1*) | OUT | Only Exercise I.3.2* is used later |\n"
        "\nClosing prose.\n",
        encoding="utf-8",
    )

    render_site(project / "blueprint", tmp_path / "out", lean_root=project)

    built = site_converter().convert(get_data((tmp_path / "out/coverage/README.md").read_text(encoding="utf-8"))[0])
    assert built.count("<strong>") == built.count("</strong>") == 2
    assert "<strong>Sums over primes $p</strong>" in built
    assert "<strong>Starred exercises (I.3.1*)</strong>" in built and "Only Exercise I.3.2* is used later" in built
    assert "<p>Closing prose.</p>" in built


def test_a_long_list_beside_evidence_is_cut_but_one_that_replaces_it_is_not(tmp_path: Path) -> None:
    """Beside evidence that stays, which links where the rest are, a row lists
    as many statements as the project's coverage_list_limit says and counts the
    others. A list that replaces the author's links is shown in full."""
    project = _project(tmp_path)
    readme = project / "blueprint/roadmap/README.md"
    readme.write_text(readme.read_text(encoding="utf-8").replace("---\n---\n", "---\ncoverage_list_limit: 1\n---\n", 1))
    (project / "blueprint/coverage/README.md").write_text(
        "# Coverage\n\n| Area | Coverage | Evidence |\n| --- | --- | --- |\n"
        "| Chapter | DECOMPOSED | [Roadmap](../roadmap/README.md) |\n"
        "| Results | DECOMPOSED | [Top](../roadmap/top.md) and [Base](../roadmap/base.md) |\n",
        encoding="utf-8",
    )
    render_site(project / "blueprint", tmp_path / "out", lean_root=project)

    page = (tmp_path / "out/coverage/README.md").read_text(encoding="utf-8")
    base = '<a class="bp-ref bp-ref-fully_proved" href="../wiki/index.html#base">Base</a>'
    top = '<a class="bp-ref bp-ref-fully_proved" href="../wiki/index.html#top">Top</a>'
    assert (
        "<summary>2 statements · 2 fully proved</summary>"
        f'<div class="bp-dependency-body">{base} <span class="bp-ref-sep">·</span> and 1 more</div>'
    ) in page
    assert f'<div class="bp-dependency-body">{base} <span class="bp-ref-sep">·</span> {top}</div>' in page


@pytest.mark.parametrize(
    ("above", "groups"),
    [
        ("# Coverage\n\n## Contract", "###"),
        # The site reads an underlined line as a heading too.
        ("# Coverage\n\nContract\n--------", "###"),
        # A heading inside a fence is no heading.
        ("# Coverage\n\n## Contract\n\n```markdown\n#### Example\n```", "###"),
        ("# Coverage\n\n###### Deep", "######"),
        ("# Coverage", "##"),
        ("What the project covers.", "##"),
    ],
)
def test_the_coverage_view_heads_its_groups_below_the_heading_above_the_table(
    tmp_path: Path, above: str, groups: str
) -> None:
    """The groups follow the landing page's order, one level below the heading
    the site shows above the table, and no deeper than an H6."""
    project = _project(tmp_path)
    (project / "blueprint/coverage/README.md").write_text(
        f"{above}\n\n| Area | Coverage | Evidence |\n| --- | --- | --- |\n"
        "| Later | DEFERRED | After the milestone |\n| Scope | MAPPED | Source audit pending |\n"
        "| Main | DECOMPOSED | [Top](../roadmap/top.md) |\n",
        encoding="utf-8",
    )

    render_site(project / "blueprint", tmp_path / "out", lean_root=project)

    page = (tmp_path / "out/coverage/README.md").read_text(encoding="utf-8")
    assert [line for line in page.splitlines() if line.endswith("}") and "{#coverage-" in line] == [
        f"{groups} Decomposed (1) {{#coverage-decomposed}}",
        f"{groups} Mapped (1) {{#coverage-mapped}}",
        f"{groups} Deferred (1) {{#coverage-deferred}}",
    ]


def test_a_coverage_view_beside_an_autolink_keeps_the_page_protected(tmp_path: Path) -> None:
    """An autolink in a cell is a "<", so render parses the page's own
    Markdown before it sits beside render's HTML, as it did before the view;
    the rows written from the cells are parsed the same way, and an autolink
    in evidence keeps the evidence."""
    project = _project(tmp_path)
    (project / "blueprint/coverage/README.md").write_text(
        "# Coverage\n\nWhat the project covers.\n\n"
        "| Area | Coverage | Evidence |\n| --- | --- | --- |\n"
        "| Results | DECOMPOSED | [Top](../roadmap/top.md) and [Base](../roadmap/base.md) |\n"
        "| **Cited** | DECOMPOSED | [Top](../roadmap/top.md) <https://example.test/paper> |\n"
        "| Elsewhere | OUT | Mapped at <https://example.test/notes>. |\n"
        "\nAfter the table.\n",
        encoding="utf-8",
    )

    report = render_site(project / "blueprint", tmp_path / "out", lean_root=project)

    page = (tmp_path / "out/coverage/README.md").read_text(encoding="utf-8")
    assert "<https://example.test/" not in page
    assert '<a href="https://example.test/notes">https://example.test/notes</a>' in page
    assert '<a href="https://example.test/paper">https://example.test/paper</a>' in page
    assert "<strong><strong>Cited</strong></strong>" in page
    assert "<p>What the project covers.</p>" in page and "<p>After the table.</p>" in page
    assert "\n## Out of scope (1) {#coverage-out}\n" in page
    assert not [warning for warning in report.warnings if "coverage view" in warning]


def test_a_coverage_page_whose_title_holds_an_autolink_keeps_its_reference_links(tmp_path: Path) -> None:
    """A "<" in the title alone makes render parse the whole page's Markdown,
    so a reference link on one side of the table finds its definition on the
    other, as it did before the view."""
    project = _project(tmp_path)
    (project / "blueprint/coverage/README.md").write_text(
        "# Coverage of <https://example.test/paper>\n\nSee [the notes][n] first.\n\n"
        "[p]: https://example.test/plan\n\n"
        "| Area | Coverage | Evidence |\n| --- | --- | --- |\n| Main | DECOMPOSED | [Top](../roadmap/top.md) |\n"
        "\nMore in [the plan][p].\n\n[n]: https://example.test/notes\n",
        encoding="utf-8",
    )

    render_site(project / "blueprint", tmp_path / "out", lean_root=project)

    page = (tmp_path / "out/coverage/README.md").read_text(encoding="utf-8")
    assert '<a href="https://example.test/notes">the notes</a>' in page
    assert '<a href="https://example.test/plan">the plan</a>' in page


def test_a_chapter_whose_title_alone_holds_a_lt_keeps_its_reference_links(tmp_path: Path) -> None:
    """A "<" in a chapter's title makes render parse the chapter's Markdown,
    each stretch between its statements with the whole page's link
    definitions, so a link before the first statement finds one written below."""
    project = _project(tmp_path)
    readme = project / "blueprint/roadmap/README.md"
    readme.write_text(
        readme.read_text(encoding="utf-8")
        .replace("# Roadmap", "# Bounds for $r<n$")
        .replace("before the main result.", "before the main result; see [the plan][p].")
        + "\n[p]: https://example.test/plan\n",
        encoding="utf-8",
    )

    render_site(project / "blueprint", tmp_path / "out", lean_root=project)

    chapter = (tmp_path / "out/wiki/README.md").read_text(encoding="utf-8")
    assert '<a href="https://example.test/plan">the plan</a>' in chapter
    assert "[the plan][p]" not in chapter


def test_a_coverage_page_shown_as_typed_gets_no_view(tmp_path: Path) -> None:
    """A tag in a cell shows the page as typed, table and all, and no view."""
    project = _project(tmp_path)
    (project / "blueprint/coverage/README.md").write_text(
        "# Coverage\n\n| Area | Coverage | Evidence |\n| --- | --- | --- |\n"
        "| Main | DECOMPOSED | [Top](../roadmap/top.md)<br>and more |\n",
        encoding="utf-8",
    )

    report = render_site(project / "blueprint", tmp_path / "out", lean_root=project)

    page = (tmp_path / "out/coverage/README.md").read_text(encoding="utf-8")
    assert "bp-as-typed" in page and "{#coverage-" not in page
    assert "coverage/README.md: the site shows it as typed until these are fixed" in report.warnings
    assert not [warning for warning in report.warnings if "coverage view" in warning]


def test_a_coverage_page_whose_published_table_is_not_the_contract_gets_no_view(tmp_path: Path) -> None:
    """Dropping comments can leave the published page a different table than
    the one audit read. The view shows only the contract's rows, so render
    publishes the page without it, protected as before, and says so."""
    project = _project(tmp_path)
    (project / "blueprint/coverage/README.md").write_text(
        "# Coverage\n\n"
        # Header and separator meet only once render drops the comment between them.
        "| Area | Coverage | Evidence |<!--\n-->\n| --- | --- | --- |\n"
        "| Unchecked | DECOMPOSED | Nothing here was read |\n\n"
        "Write `<!--` to open a note. <!-- dropped by render -->\n\n"
        "| Area | Coverage | Evidence |\n| --- | --- | --- |\n| Checked | DECOMPOSED | [Top](../roadmap/top.md) |\n",
        encoding="utf-8",
    )

    report = render_site(project / "blueprint", tmp_path / "out", lean_root=project)

    assert (
        "coverage/README.md: the page render publishes does not hold the contract's table as audit reads it, "
        "so the site shows the page without the coverage view"
    ) in report.warnings
    page = (tmp_path / "out/coverage/README.md").read_text(encoding="utf-8")
    assert "{#coverage-" not in page and "bp-dependencies" not in page
    assert "<td>Unchecked</td>" in page


def test_a_hoisted_body_keeps_its_other_links_working(tmp_path: Path) -> None:
    """The body moves up a directory, so its relative links must move with it."""
    project = _project(tmp_path)
    (project / "blueprint/sources.md").write_text("# Paper\n", encoding="utf-8")
    nested = project / "blueprint/roadmap/chapter/deep.md"
    nested.parent.mkdir(parents=True)
    (nested.parent / "README.md").write_text("# Chapter\n", encoding="utf-8")
    write_annotated(
        nested,
        "---\ndeclaration: theorem\n---\n\n# Deep\n\nBody.\n\n"
        "## Sources\n\n- [Paper](../../sources.md)\n",
    )
    render_site(project / "blueprint", tmp_path / "out", lean_root=project)

    chapter = (tmp_path / "out/wiki/chapter/README.md").read_text(encoding="utf-8")
    assert "[Paper](../../sources.md)" in chapter


def test_a_link_to_the_chapters_own_directory_is_published(tmp_path: Path) -> None:
    """``./`` on a chapter page is the page's own directory, where the page is published too, so it stays."""
    project = _project(tmp_path)
    readme = project / "blueprint/roadmap/README.md"
    readme.write_text(
        readme.read_text(encoding="utf-8").replace(
            "This chapter develops",
            "See [this folder](./) and [its results](./#results). This chapter develops",
        ),
        encoding="utf-8",
    )
    render_site(project / "blueprint", tmp_path / "out", lean_root=project)

    chapter = (tmp_path / "out/wiki/README.md").read_text(encoding="utf-8")
    assert "[this folder](./)" in chapter
    assert "[its results](./#results)" in chapter


def test_a_hoisted_body_can_link_to_the_chapter_it_lands_on(tmp_path: Path) -> None:
    """``../`` from a leaf one level below its chapter names the page its body is published on."""
    project = _project(tmp_path)
    leaf = project / "blueprint/roadmap/chapter/definitions/deep.md"
    leaf.parent.mkdir(parents=True)
    (project / "blueprint/roadmap/chapter/README.md").write_text("# Chapter\n", encoding="utf-8")
    write_annotated(
        leaf,
        "---\ndeclaration: def\n---\n\n# Deep\n\nSee [the chapter](../).\n",
    )
    render_site(project / "blueprint", tmp_path / "out", lean_root=project)

    chapter = (tmp_path / "out/wiki/chapter/README.md").read_text(encoding="utf-8")
    assert "[the chapter](.)" in chapter


def test_render_leaves_an_unpublished_folder_out(tmp_path: Path) -> None:
    project = _project(tmp_path)
    drafts = project / "blueprint" / "roadmap" / "drafts"
    drafts.mkdir()
    (drafts / "README.md").write_text("---\npublished: false\n---\n\n# Drafts\n", encoding="utf-8")
    idea = drafts / "idea.md"
    idea.write_text("# Idea\n\nAn idea.\n", encoding="utf-8")
    # Nothing in it is refused, since none of it is published.
    (drafts / "scratch.log").write_text("local\n", encoding="utf-8")
    revision = publication_source_revision(project / "blueprint")

    render_site(project / "blueprint", tmp_path / "out", lean_root=project)

    assert (tmp_path / "out" / "wiki" / "README.md").exists()
    assert not (tmp_path / "out" / "wiki" / "drafts").exists()
    idea.write_text(idea.read_text(encoding="utf-8") + "\nAn edit.\n", encoding="utf-8")
    assert publication_source_revision(project / "blueprint") == revision


@pytest.mark.parametrize(
    ("folder", "authored"),
    [
        ("drafts", "dependencies/chapters/drafts.md"),
        ("drafts", "dependencies/chapters/drafts.md/notes.md"),
        ("part/drafts", "dependencies/scopes/part/drafts.md"),
    ],
    ids=["chapter-page", "folder-at-chapter-page", "scope-page"],
)
def test_check_plans_no_page_for_an_article_in_an_unpublished_folder(
    tmp_path: Path, folder: str, authored: str
) -> None:
    """Render writes no page for a chapter or scope in a folder that says
    published: false, so check says nothing of a file at that page's path,
    which render publishes (#724)."""
    project = _project(tmp_path)
    blueprint = project / "blueprint"
    drafts = blueprint / "roadmap" / folder
    drafts.mkdir(parents=True)
    if folder == "part/drafts":
        (drafts.parent / "README.md").write_text("# Part\n\nA chapter.\n", encoding="utf-8")
    (drafts / "README.md").write_text("---\npublished: false\n---\n\n# Drafts\n\n- [Idea](idea.md)\n", encoding="utf-8")
    (drafts / "idea.md").write_text("---\ndeclaration: lemma\n---\n\n# Idea\n\nAn idea.\n", encoding="utf-8")
    (blueprint / authored).parent.mkdir(parents=True, exist_ok=True)
    (blueprint / authored).write_text("# My own page\n", encoding="utf-8")
    out = tmp_path / "out"

    issues = render_module.publication_issues(load_graph(blueprint), blueprint)
    report = render_site(blueprint, out, lean_root=project)

    assert not [issue for issue in issues if "drafts.md" in issue]
    assert not [warning for warning in report.warnings if "drafts.md" in warning]
    inventory = json.loads((out / PUBLICATION_MANIFEST).read_text(encoding="utf-8"))["inventory"]
    assert inventory["published"][authored] == authored.removesuffix(".md") + ".html"
    assert "My own page" in (out / authored).read_text(encoding="utf-8")


def test_render_leaves_atlas_json_out_of_the_site(tmp_path: Path) -> None:
    """atlas.json may name an article in an unpublished folder, and nothing on the site reads it.

    The explorer takes the published articles' areas from its own payload.
    """
    project = _project(tmp_path)
    blueprint = project / "blueprint"
    drafts = blueprint / "roadmap" / "drafts"
    drafts.mkdir()
    (drafts / "README.md").write_text("---\npublished: false\n---\n\n# Drafts\n", encoding="utf-8")
    (drafts / "idea.md").write_text("# Secret idea\n\nAn idea.\n", encoding="utf-8")
    (blueprint / "atlas.json").write_text(
        json.dumps({"schema": "autoform-atlas/v1", "areas": {"Algebra": ["base", "drafts/idea"]}}),
        encoding="utf-8",
    )
    out = tmp_path / "out"

    render_site(blueprint, out, lean_root=project)

    assert not [path for path in out.rglob("*") if path.name.casefold() == "atlas.json"]
    assert not [path for path in out.rglob("*") if path.is_file() and b"drafts/idea" in path.read_bytes()]
    payload = json.loads((out / "dependencies/chapters/roadmap.json").read_text(encoding="utf-8"))
    assert {node["id"]: node["area"] for node in payload["nodes"]}["base"] == "Algebra"
    manifest = json.loads((out / PUBLICATION_MANIFEST).read_text(encoding="utf-8"))
    assert "atlas.json" not in manifest["files"]
    assert manifest["source_revision"] == publication_source_revision(blueprint)
    render_site(blueprint, out, lean_root=project)  # the site it wrote may be replaced


def test_a_link_to_atlas_json_keeps_only_its_text(tmp_path: Path) -> None:
    """The site leaves atlas.json out, so a page's link to it would break a strict build."""
    project = _project(tmp_path)
    blueprint = project / "blueprint"
    (blueprint / "atlas.json").write_text(
        json.dumps({"schema": "autoform-atlas/v1", "areas": {"Algebra": ["base"]}}), encoding="utf-8"
    )
    readme = blueprint / "roadmap" / "README.md"
    readme.write_text(readme.read_text(encoding="utf-8") + "\nSee [the atlas](../atlas.json).\n", encoding="utf-8")
    out = tmp_path / "out"

    render_site(blueprint, out, lean_root=project)

    published = (out / "wiki" / "README.md").read_text(encoding="utf-8")
    assert "See the atlas." in published
    assert "atlas.json" not in published


def test_render_does_not_warn_about_atlas_entries_for_unpublished_articles(tmp_path: Path) -> None:
    """Check reads the whole vault and accepts these entries; render, which reads less, accepts them too."""
    project = _project(tmp_path)
    blueprint = project / "blueprint"
    drafts = blueprint / "roadmap" / "drafts"
    drafts.mkdir()
    (drafts / "README.md").write_text("---\npublished: false\n---\n\n# Drafts\n", encoding="utf-8")
    (drafts / "idea.md").write_text("# Idea\n\nAn idea.\n", encoding="utf-8")
    (blueprint / "atlas.json").write_text(
        json.dumps({"schema": "autoform-atlas/v1", "areas": {"Algebra": ["drafts", "drafts/idea", "missing"]}}),
        encoding="utf-8",
    )
    missing = "atlas.json: 'missing' under 'Algebra' is ignored, since no roadmap node has that id"

    report = render_site(blueprint, tmp_path / "out", lean_root=project)

    assert [warning for warning in report.warnings if warning.startswith("atlas.json")] == [missing]
    assert [f"atlas.json: {omission}" for omission in atlas_omissions(load_graph(blueprint))] == [missing]


def test_malformed_link_targets_are_published_as_written(tmp_path: Path) -> None:
    """Issue #305: an unbalanced IPv6 bracket or a decoded NUL stopped render in a traceback.

    Neither names a file, so each link is left as written, the way a URL is: in
    a statement, under Sources, and on a chapter page, which render also reads
    for statement slots and for the book's page order.
    """
    project = _project(tmp_path)
    ipv6, nul = "https://[2001:db8::1/paper", "../sources/a%00.md"
    top = project / "blueprint/roadmap/top.md"
    _edit(top, "The main result.", f"The main result, after [the paper]({ipv6}) and [the note]({nul}).")
    _edit(top, "- [Paper](../sources.md)", f"- [Paper]({ipv6})")
    readme = project / "blueprint/roadmap/README.md"
    _edit(readme, "- [Top](top.md)\n", f"- [Top](top.md)\n- [Reprint]({ipv6})\n- [Notes]({nul})\n")

    render_site(project / "blueprint", tmp_path / "out", lean_root=project)

    chapter = (tmp_path / "out/wiki/README.md").read_text(encoding="utf-8")
    assert f"after [the paper]({ipv6}) and [the note]({nul})." in chapter
    assert f"- [Paper]({ipv6})" in chapter
    assert f"- [Reprint]({ipv6})\n- [Notes]({nul})" in chapter


def test_a_protected_article_preserves_malformed_link_targets(tmp_path: Path) -> None:
    project = _project(tmp_path)
    ipv6, nul = "https://[2001:db8::1/paper", "../sources/a%00.md"
    article = project / "blueprint/roadmap/top.md"
    _edit(article, "The main result.", f"For r<n, see [the paper]({ipv6}) and [the note]({nul}).")
    original = article.read_bytes()

    render_site(project / "blueprint", tmp_path / "out", lean_root=project)
    chapter = (tmp_path / "out/wiki/README.md").read_text(encoding="utf-8")
    tree = html5lib.parse(site_converter().convert(chapter), treebuilder="etree", namespaceHTMLElements=False)
    card = next(el for el in tree.iter() if el.get("data-autoform-node-id") == "top")
    statement = next(el for el in card.iter() if "bp-thmcontent" in el.get("class", "").split())
    assert [(el.text, el.get("href")) for el in _authored_body_elements(statement) if el.tag == "a"] == [
        ("the paper", ipv6), ("the note", nul),
    ]
    witnesses = [el for el in statement.iter() if "bp-body-link-validation" in el.get("class", "").split()]
    assert len(witnesses) == 1 and "hidden" in witnesses[0].attrib
    assert [el.get("href") for el in witnesses[0].iter("a")] == [ipv6, nul]
    assert " ".join("".join(statement.itertext()).split()) == "For r<n, see the paper and the note."
    assert article.read_bytes() == original


def test_unresolved_declarations_are_reported_not_linked(tmp_path: Path) -> None:
    project = _project(tmp_path)
    write_annotated(
        project / "blueprint/roadmap/top.md",
        "---\ndeclaration: theorem\nstatement: formalized\nlean: Project.absent\n---\n"
        "\n# Top\n",
    )
    report = render_site(project / "blueprint", tmp_path / "out", lean_root=project)

    assert report.unresolved == ["declaration not found in the Lean sources: top: Project.absent"]
    page = (tmp_path / "out/wiki/README.md").read_text(encoding="utf-8")
    assert "not found in the Lean sources" in page


def test_a_declaration_beside_an_earlier_private_twin_is_located_at_the_public_one(tmp_path: Path) -> None:
    project = _project(tmp_path)
    (project / "Project" / "A.lean").write_text("private theorem Project.top : True := trivial\n", encoding="utf-8")

    report = render_site(project / "blueprint", tmp_path / "out", lean_root=project)

    assert report.unresolved == []
    page = (tmp_path / "out/wiki/README.md").read_text(encoding="utf-8")
    assert '<code>Project.top</code> <span class="bp-where">Project/Basic.lean</span>' in page


def test_a_declaration_defined_twice_is_reported_not_located(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    project = _project(tmp_path)
    (project / "Project" / "A.lean").write_text("theorem Project.top : True := trivial\n", encoding="utf-8")

    report = render_site(project / "blueprint", tmp_path / "out", lean_root=project)

    message = (
        "declaration defined more than once in the Lean sources: top: Project.top "
        "(Project/A.lean:1, Project/Basic.lean:5)"
    )
    assert report.unresolved == [message]
    page = (tmp_path / "out/wiki/README.md").read_text(encoding="utf-8")
    assert '<code>Project.top</code> <span class="bp-missing">defined more than once in the Lean sources</span>' in page
    arguments = ["render", str(project / "blueprint"), "--output", str(tmp_path / "again"), "--require-declarations"]
    assert main([*arguments, "--lean-root", str(project)]) == 1
    assert f"warning: {message}" in capsys.readouterr().out.splitlines()


def test_stale_generated_files_are_not_republished(tmp_path: Path) -> None:
    project = _project(tmp_path)
    revision = publication_source_revision(project / "blueprint")
    (project / "blueprint/dependencies.html").write_text("stale", encoding="utf-8")
    (project / "blueprint/dependencies.json").write_text("stale", encoding="utf-8")
    (project / "blueprint/progress.md").write_text("stale", encoding="utf-8")
    render_site(project / "blueprint", tmp_path / "out", lean_root=project)

    # Render writes its own stub at dependencies.html, never the vault's stale copy.
    assert (tmp_path / "out/dependencies.html").read_text(encoding="utf-8") != "stale"
    assert not (tmp_path / "out/dependencies.md").exists()
    assert not (tmp_path / "out/progress.md").exists()
    # The capture never reads a generated name at the root, so no stale copy is hashed.
    assert publication_source_revision(project / "blueprint") == revision


def test_a_nested_article_named_like_a_generated_view_is_published(tmp_path: Path) -> None:
    """Generated views occupy only the publication root.

    Matching their names at any depth dropped an authored chapter's
    ``progress.md`` from the captured blueprint, so a dependency on it failed
    to resolve during render although ``check`` accepted the live tree.
    """
    project = _project(tmp_path)
    chapter = project / "blueprint/roadmap/ch"
    chapter.mkdir()
    (chapter / "README.md").write_text(
        "# Chapter\n\n- [Progress](progress.md)\n- [Uses](uses.md)\n- [Structure](structure.md)\n",
        encoding="utf-8",
    )
    write_annotated(
        chapter / "progress.md",
        "---\ndeclaration: def\n---\n\n# Progress\n\nA definition named like a generated page.\n",
    )
    write_annotated(
        chapter / "uses.md",
        "---\ndeclaration: theorem\n---\n\n# Uses\n\nA result.\n\n## Depends on\n\n- [Progress](progress.md)\n",
    )
    (chapter / "structure.md").write_text("# Structure\n\nProse named like a generated page.\n", encoding="utf-8")

    report = render_site(project / "blueprint", tmp_path / "out", lean_root=project)

    out = tmp_path / "out"
    assert report.nodes == 4
    search_index = json.loads((out / "dependencies/index.json").read_text(encoding="utf-8"))
    assert {"ch/progress", "ch/structure"} <= {node["id"] for node in search_index["nodes"]}
    assert 'id="progress"' in (out / "wiki/ch/README.md").read_text(encoding="utf-8")
    assert "Prose named like a generated page." in (out / "wiki/ch/structure.md").read_text(encoding="utf-8")
    vault_structure = (out / "structure.html").read_text(encoding="utf-8")
    assert '<a href="wiki/index.html">Structure</a>' in vault_structure


def test_authored_mermaid_survives_while_generated_graph_pages_use_the_explorer(
    tmp_path: Path,
) -> None:
    project = _project(tmp_path)
    (project / "blueprint/notes.md").write_text(
        "# Notes\n\n```mermaid\ngraph LR\n  authored --> diagram\n```\n",
        encoding="utf-8",
    )

    render_site(project / "blueprint", tmp_path / "out", lean_root=project)

    assert "```mermaid" in (tmp_path / "out/notes.md").read_text(encoding="utf-8")



def test_links_keep_text_contrast_on_every_surface_in_both_schemes() -> None:
    css = render_module._stylesheet()
    blocks = {
        "light": re.search(r":root \{([^}]+)\}", css),
        "dark": re.search(r"\[data-md-color-scheme=slate\] \{([^}]+)\}", css),
    }
    for scheme, block in blocks.items():
        assert block is not None, scheme
        colours = dict(re.findall(r"--(bp-[\w-]+): (#[0-9A-Fa-f]{6});", block.group(1)))
        for background in ("bp-surface", "bp-sunken", "bp-page"):
            assert contrast(colours["bp-link"], colours[background]) >= 4.5, (scheme, background)


def _rgb(colour: str) -> str:
    """``#RRGGBB`` as jsdom computes it."""
    return "rgb({}, {}, {})".format(*(int(colour[index : index + 2], 16) for index in (1, 3, 5)))


def test_every_status_is_drawn_in_its_own_colours_in_both_schemes() -> None:
    """A status's mark, card rule, reference dot and swatch take its colours, and the dark scheme's take its dark ones.

    The rules are generated for each status in each scheme, and an inventory swatch's dark rule went missing with no
    test noticing: in the dark scheme it kept its light colours. A dot is a few pixels wide, so a status with a
    tinted fill is drawn solid in its stroke, and an outlined one as a ring. A reference without a status, as a
    project that tracks no Lean writes them, has no dot: one would read as "planned".
    """
    states = [*STATES, *INVENTORY_STATES]
    cards = "".join(
        f'<div class="bp-{state.key}" data-key="{state.key}"><span class="bp-mark"></span>'
        f'<div class="bp-thmcontent"></div><a class="bp-ref bp-ref-{state.key}" href="#">ref</a>'
        f'<span class="bp-swatch bp-swatch-{state.key}"></span></div>'
        for state in states
    )
    drawn = styled(
        cards + '<a class="bp-ref" id="untracked" href="#">ref</a>',
        r"""
        // jsdom computes no ::before, so the rules for one are matched here, the later winning as jsdom's cascade does.
        const rules = Array.from(document.styleSheets[0].cssRules).filter((rule) => rule.selectorText);
        const parts = (list) => list.split(/,(?![^(]*\))/).map((part) => part.trim());
        const before = (element, property) => rules
          .filter((rule) => parts(rule.selectorText).some((part) => part.endsWith("::before")
            && element.matches(part.slice(0, -"::before".length))))
          .map((rule) => rule.style.getPropertyValue(property)).filter(Boolean).pop() || null;
        const hex = (value) => value && window.getComputedStyle(Object.assign(document.createElement("i"),
          {style: `color: ${value}`})).color;
        const read = () => Object.fromEntries(Array.from(document.querySelectorAll("[data-key]"), (card) => {
          const style = (selector) => window.getComputedStyle(card.querySelector(selector));
          const ref = card.querySelector(".bp-ref");
          return [card.dataset.key, {
            mark: style(".bp-mark").color, rule: style(".bp-thmcontent").borderLeftColor,
            swatch: [style(".bp-swatch").backgroundColor, style(".bp-swatch").borderTopColor],
            dot: [hex(before(ref, "background")), hex(before(ref, "border-color"))],
          }];
        }));
        const light = read();
        document.body.setAttribute("data-md-color-scheme", "slate");
        return {light, dark: read(), untracked: before(document.getElementById("untracked"), "content")};
        """,
    )
    assert drawn["untracked"] is None
    for scheme in ("light", "dark"):
        assert set(drawn[scheme]) == {state.key for state in states}, scheme
        for state in states:
            fill, stroke = (state.fill, state.stroke) if scheme == "light" else (state.dark_fill, state.dark_stroke)
            shown = drawn[scheme][state.key]
            marks = ("swatch", "dot") if state in STATES else ("swatch",)
            if state in STATES:
                assert (shown["mark"], shown["rule"]) == (_rgb(stroke), _rgb(stroke)), (scheme, state.key)
            for mark in marks:
                background, border = shown[mark]
                assert border == _rgb(stroke) and background in {_rgb(fill), _rgb(stroke)}, (scheme, state.key, mark)
                # Solid when the light fill is a tint, a ring when it is white.
                assert (background == border) == (state.fill != "#FFFFFF"), (scheme, state.key, mark)


def test_the_reading_measure_reaches_running_text_in_the_explorer_pane(tmp_path: Path) -> None:
    """The pane's 72ch measure must reach the text the pane actually holds.

    The explorer moves a page's whole `.bp-reading-source` into its
    `.bp-reading-body` article, so the paragraphs are grandchildren of the
    article. A rule written against the article's children matched nothing.
    The article itself spans the pane: the reading column's measure does not
    cap it.
    """
    _render(tmp_path)
    chapter = (tmp_path / "out/wiki/README.md").read_text(encoding="utf-8")
    widths = styled(
        _page_html(chapter),
        """
        // What the explorer does with the page; the WebKit tests check that it does.
        const article = Object.assign(document.createElement("article"), {className: "bp-reading-body md-typeset"});
        article.append(document.querySelector(".bp-reading-source"));
        document.body.append(article);
        const width = (element) => window.getComputedStyle(element).maxWidth;
        return [width(article), Array.from(article.querySelectorAll(".bp-reading-source > p"), width)];
        """,
    )
    assert widths[0] == "none"
    assert widths[1] and set(widths[1]) == {"72ch"}


def test_material_links_and_chrome_take_the_blueprint_blue() -> None:
    material = pytest.importorskip("material")
    css = render_module._stylesheet()
    rule = re.search(r"\[data-md-color-scheme\]\[data-md-color-primary\] \{([^}]+)\}", css)

    # One rule over the scheme-switching bp tokens, so breadcrumbs and book
    # links use the explorer's blue in both schemes.
    assert rule is not None
    assert "--md-primary-fg-color: var(--bp-blue);" in rule.group(1)
    assert "--md-accent-fg-color: var(--bp-link-hover);" in rule.group(1)
    assert "--md-typeset-a-color: var(--bp-link);" in rule.group(1)
    assert css.index("[data-md-color-scheme=slate] {") < rule.start()

    # The rule wins on order alone, so it must match body, and no rule in
    # Material's palette may set these tokens with more than two attributes
    # (a :not() counts as the attribute inside it).
    templates = Path(material.__file__).parent / "templates"
    assert "data-md-color-primary=" in (templates / "base.html").read_text(encoding="utf-8")
    (palette,) = (templates / "assets/stylesheets").glob("palette.*.min.css")
    tokens = re.compile(r"--md-(?:primary-fg|accent-fg|typeset-a)-color:")
    rules = re.findall(r"([^{}]+)\{([^{}]*)\}", palette.read_text(encoding="utf-8"))
    selectors = [s for selector, body in rules if tokens.search(body) for s in selector.split(",")]
    assert selectors
    for selector in selectors:
        bare = re.sub(r":not\((\[[^\]]+\])\)", r"\1", selector.strip())
        assert re.fullmatch(r"(?:\[[^\]]+\]){1,2}", bare), selector


_MERMAID_HARNESS = Path(__file__).with_name("mermaid_harness.js")


def test_the_site_draws_authored_diagrams_locked_down_and_only_where_a_page_has_one(tmp_path: Path) -> None:
    """Generated maps are the explorer, so every diagram is one an author wrote.

    Strict mode drops click callbacks and labels draw as plain text, and a page
    without a diagram never loads Mermaid, while a site configuration that
    still loads it globally keeps working; the script asks for the pinned
    build's bytes only, and a copy the browser refuses leaves the diagrams as
    written, with a console error. An element of the class render once gave
    its own graphs is drawn the same way, and no palette is added to any
    diagram. Diagrams are drawn one at a time, a scheme change's redraw waits
    for the pass before it, and a diagram that fails leaves the others drawn.
    """
    check_jsdom()
    script = tmp_path / "blueprint-mermaid.js"
    script.write_text(render_module._mermaid_script(), encoding="utf-8")
    blocks = [
        ("mermaid bp-graph", "graph LR\n  a --> b"),
        ("mermaid", 'flowchart LR\n  A\n  click A call eval("document.title=1")'),
        ("mermaid", "sequenceDiagram\n  A->>B: hi"),
        ("mermaid", "graph LR\n  broken"),
        ("mermaid", "graph TD\n  later --> drawn"),
    ]

    result = json.loads(
        subprocess.run(
            [NODE, str(_MERMAID_HARNESS), str(script), json.dumps(blocks)], capture_output=True, text=True, check=True
        ).stdout
    )

    assert result["none"] == {
        "calls": [], "errors": [], "mostInFlight": 0, "selectors": [".mermaid"], "sources": [], "drawn": []
    }
    loaded = result["loaded"]
    assert loaded["selectors"] == [".mermaid"]
    assert loaded["sources"] == [[site_files_module.MERMAID_LIBRARY, site_files_module.MERMAID_INTEGRITY, "anonymous"]]
    # Each diagram is drawn from its source as written, strictly and with
    # plain-text labels that no directive can turn back into HTML, the whole
    # light pass before the dark one.
    secure = ["secure", "securityLevel", "startOnLoad", "maxTextSize", "suppressErrorRendering", "maxEdges", "htmlLabels"]
    assert loaded["calls"] == [
        call
        for theme in ("neutral", "dark")
        for _classes, diagram in blocks
        for call in (
            ["initialize", "strict", False, False, theme, secure, False],
            ["render", diagram],
            *([] if "broken" in diagram else [["bind"]]),
        )
    ]
    assert loaded["mostInFlight"] == 1
    assert loaded["errors"] == ["autoform: a diagram could not be drawn"] * 2
    assert loaded["drawn"] == ["" if "broken" in diagram else f"<svg>{diagram}</svg>" for _classes, diagram in blocks]
    preloaded = result["preloaded"]
    assert preloaded["sources"] == []
    assert preloaded["calls"][:3] == [
        ["initialize", "strict", False, False, "neutral", secure, False],
        ["render", "graph TD\n  c --> d"],
        ["bind"],
    ]
    assert preloaded["drawn"] == ["<svg>graph TD\n  c --> d</svg>"]
    refused = result["refused"]
    assert (refused["calls"], refused["drawn"]) == ([], [""])
    assert refused["errors"] == ["autoform: Mermaid could not load; diagrams are left as written"]
    # A heading "Mermaid" is no library, and neither are two elements that share the
    # id, which raw HTML can do and the browser shows as a collection: the page still
    # loads the pinned build and draws.
    for run, diagram in (("named", "graph TD\n  g --> h"), ("collection", "graph TD\n  i --> j")):
        assert result[run]["sources"] == loaded["sources"]
        assert (result[run]["errors"], result[run]["drawn"]) == ([], [f"<svg>{diagram}</svg>"])


def test_the_generated_script_is_valid_javascript(tmp_path: Path) -> None:
    check_jsdom()
    _render(tmp_path)
    for name in ("blueprint-mermaid.js", "blueprint-dag.js"):
        script = tmp_path / "out/javascripts" / name
        result = subprocess.run([NODE, "--check", str(script)], capture_output=True, text=True)
        assert result.returncode == 0, result.stderr


@pytest.mark.parametrize("destination", ("same", "child", "parent"))
def test_refuses_overlapping_source_and_output(tmp_path: Path, destination: str) -> None:
    project = _project(tmp_path)
    blueprint = project / "blueprint"
    output = {
        "same": blueprint,
        "child": blueprint / "site-src",
        "parent": project,
    }[destination]

    with pytest.raises(PublicationError, match="must be disjoint"):
        render_site(blueprint, output)


@pytest.mark.parametrize(
    ("reason", "message"),
    [
        (None, "Lean sources could not be indexed"),
        (
            "permission denied: Project/Secret.lean",
            "Lean sources could not be indexed: permission denied: Project/Secret.lean",
        ),
    ],
)
def test_render_translates_source_index_io_failure(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, reason: str | None, message: str
) -> None:
    project = _project(tmp_path)

    def fail_linker(root: Path, **kwargs: object):
        if reason is not None:
            raise LeanSourceError(reason)
        raise OSError(f"private host detail: {root}")

    monkeypatch.setattr("autoform_cli.ui.render.snapshot_project_sources", fail_linker)

    with pytest.raises(PublicationError) as error:
        render_site(project / "blueprint", tmp_path / "out", lean_root=project)

    assert error.value.issues == (message,)
    assert str(tmp_path) not in str(error.value)


def test_render_is_deterministic_and_records_a_path_free_manifest(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    project = _project(tmp_path)
    ref = _commit_project(project)
    revision = ("0.6.0", "1cf2ca825fec5e6d3303e24374e218bf3e8ab5c1", "")
    monkeypatch.setattr(render_module, "autoform_revision", lambda: revision)
    outputs = [tmp_path / "first", tmp_path / "second"]
    for output in outputs:
        render_site(
            project / "blueprint",
            output,
            lean_root=project,
            repository_url="https://github.com/owner/repo",
            ref=ref,
        )

    def files(root: Path) -> dict[str, bytes]:
        return {
            path.relative_to(root).as_posix(): path.read_bytes()
            for path in sorted(root.rglob("*"))
            if path.is_file()
        }

    first = files(outputs[0])
    assert first == files(outputs[1])
    manifest = json.loads(first[PUBLICATION_MANIFEST])
    assert manifest == {
        "complete": True,
        "coverage": {
            "complete": False,
            "counts": {
                "DECOMPOSED": 0,
                "DEFERRED": 0,
                "INVENTORIED": 0,
                "MAPPED": 1,
                "OUT": 0,
            },
            "schema": "autoform-coverage/v2",
            "source_path": "coverage/README.md",
            "source_sha256": manifest["coverage"]["source_sha256"],
        },
        "autoform": {"version": "0.6.0", "commit": revision[1], "source": None},
        "dependencies": 1,
        "directories": manifest["directories"],
        "files": manifest["files"],
        "git_ref": ref,
        "inventory": {
            "basis": "commit",
            "published": {
                "README.md": "index.html",
                "coverage/README.md": "coverage/index.html",
                "roadmap/README.md": "wiki/index.html",
                "roadmap/base.md": "wiki/index.html#base",
                "roadmap/top.md": "wiki/index.html#top",
            },
            "linked": {},
            "omitted": _PROJECT_ANNOTATIONS,
        },
        "lean_source_revision": manifest["lean_source_revision"],
        "nodes": 3,
        "schema": "autoform-publication/v3",
        "source": "blueprint/roadmap Markdown",
        "source_revision": manifest["source_revision"],
        "views": ["book", "progress", "project", "chapter", "full"],
    }
    assert re.fullmatch(r"[0-9a-f]{64}", manifest["source_revision"])
    assert manifest["files"] == {
        path: hashlib.sha256(data).hexdigest() for path, data in first.items() if path != PUBLICATION_MANIFEST
    }
    assert str(tmp_path).encode() not in b"".join(first.values())


def test_publication_json_says_where_each_file_render_read_went(tmp_path: Path) -> None:
    """Every file render read, and every folder capture skipped, has its URL
    on the site, as MkDocs builds it, or the reason the site leaves it out
    (#593, #670)."""
    project = _project(tmp_path)
    blueprint = project / "blueprint"
    for name, data in {
        ".implementation-notes/plan.md": b"# Plan\n",
        "roadmap/.draft.md": b"# Draft\n",
        "roadmap/drafts/README.md": b"---\npublished: false\n---\n\n# Drafts\n",
        "roadmap/drafts/idea.md": b"# Idea\n",
        "roadmap/drafts/inner/README.md": b"---\npublished: false\n---\n\n# Inner\n",
        "roadmap/drafts/inner/plan.md": b"# Plan\n",
        "roadmap/README.md": b"---\n---\n\n# Roadmap\n\n- [Base](base.md)\n- [Top](top.md)\n- [Lemma](<lemma \xc3\xa9.md>)\n"
        b"- [Guide](Index.md)\n",
        "roadmap/Index.md": b"---\n---\n\n# Guide\n\nA narrative page.\n",
        "notes/readme.md": b"# Notes\n",
        "guides/Index.md": b"# Guides\n",
        "templates/note.md": b"# {{title}}\n",
        "figures/torus.png": b"\x89PNG\r\n\x1a\n",
        "figures/unit circle\u00e9.png": b"\x89PNG\r\n\x1a\n",
        "progress.md": b"# Progress\n",
        "atlas.json": json.dumps({"schema": "autoform-atlas/v1", "areas": {"Algebra": ["base"]}}).encode(),
        "board.canvas": b"{}",
        "notes.docx": b"PK",
        "legacy.md": b"# Legacy \xff\n",
        "readbacks/top.json": b"{}",
        "libraries/names.jsonl": b"{}\n",
        "links/notes.jsonl": b"\n",
        "SUMMARY.md": b"- [Old](README.md)\n",
        "javascripts/mathjax.js": b"window.MathJax = {};\n",
    }.items():
        (blueprint / name).parent.mkdir(parents=True, exist_ok=True)
        (blueprint / name).write_bytes(data)
    write_annotated(blueprint / "roadmap/lemma \u00e9.md", "---\ndeclaration: lemma\n---\n\n# Lemma\n\nA lemma.\n")

    render_site(blueprint, tmp_path / "out", lean_root=project)

    manifest = json.loads((tmp_path / "out" / PUBLICATION_MANIFEST).read_text(encoding="utf-8"))
    assert manifest["inventory"] == {
        "basis": "capture",
        "published": {
            "README.md": "index.html",
            "coverage/README.md": "coverage/index.html",
            "figures/torus.png": "figures/torus.png",
            "figures/unit circle\u00e9.png": "figures/unit%20circle%C3%A9.png",
            "guides/Index.md": "guides/Index.html",
            "notes/readme.md": "notes/readme.html",
            "roadmap/Index.md": "wiki/Index.html",
            "roadmap/README.md": "wiki/index.html",
            "roadmap/base.md": "wiki/index.html#base",
            "roadmap/lemma \u00e9.md": "wiki/index.html#lemma%20%C3%A9",
            "roadmap/top.md": "wiki/index.html#top",
        },
        "linked": {},
        "omitted": {
            ".implementation-notes": "hidden",
            "SUMMARY.md": "generated",
            "atlas.json": "graph-input",
            "board.canvas": "canvas",
            "javascripts/mathjax.js": "mathjax-config",
            "legacy.md": "not-utf8",
            "libraries/names.jsonl": "graph-input",
            "links/notes.jsonl": "graph-input",
            **_PROJECT_ANNOTATIONS,
            "links/roadmap/lemma \u00e9.jsonl": "graph-input",
            "notes.docx": "unsupported-type",
            "progress.md": "generated",
            "readbacks/top.json": "review-testimony",
            "roadmap/.draft.md": "hidden",
            "roadmap/drafts": "unpublished",
            "templates": "mkdocs-excluded",
        },
    }
    _accounts_once(manifest["inventory"], [path.relative_to(blueprint).as_posix() for path in blueprint.rglob("*") if path.is_file()])
    # In MkDocs only a page named exactly README or index is a folder's index; each explorer names its page's URL.
    for page, href in {"notes/readme.md": "readme.html", "guides/Index.md": "Index.html", "wiki/Index.md": "Index.html"}.items():
        assert f'data-page-href="{href}"' in (tmp_path / "out" / page).read_text(encoding="utf-8")


def _accounts_once(inventory: dict, files: list[str]) -> None:
    """Each file is a key of one map, or lies in the one folder key that
    stands for it; no key is a file's twin, and none names nothing."""

    keys = [key for name in ("published", "linked", "omitted") for key in inventory[name]]
    assert len(keys) == len(set(keys))
    for name in files:
        assert sum(name == key or name.startswith(f"{key}/") for key in keys) == 1, name
    assert all(any(name == key or name.startswith(f"{key}/") for name in files) for key in keys)


@pytest.mark.parametrize("basis", ["capture", "commit"])
def test_an_unpublished_folders_annotations_are_one_inventory_key(tmp_path: Path, basis: str) -> None:
    """An annotation file is named after its article, so where the writer keeps an unpublished folder's
    annotations, in links/ and links/mathlib/, the inventory keys only that place, as it keys the folder (#601).
    A top-level templates/ folder's place keeps its own reason. Pages renders at the verified commit, so that
    basis keys it too."""
    project = _project(tmp_path)
    blueprint = project / "blueprint"
    for name, data in {
        "roadmap/drafts/README.md": b"---\npublished: false\n---\n\n# Drafts\n",
        "roadmap/drafts/secret-lemma.md": b"# Secret lemma\n",
        "roadmap/drafts/inner/README.md": b"---\npublished: false\n---\n\n# Inner\n",
        "roadmap/drafts/inner/secret-plan.md": b"# Secret plan\n",
        "templates/daily.md": b"# Daily\n",
    }.items():
        (blueprint / name).parent.mkdir(parents=True, exist_ok=True)
        (blueprint / name).write_bytes(data)
    facts = {"declaration": "lemma", "mathlib": "true", "mathlib_declaration": "Nat.succ_ne_zero"}
    for page in ("roadmap/drafts/secret-lemma.md", "roadmap/drafts/inner/secret-plan.md", "templates/daily.md"):
        changes = annotation_writer.encode(blueprint, blueprint / page, facts)
        annotation_writer.write({path: data for path, data in changes.items() if data is not None}, {})

    if basis == "commit":
        ref = _commit_project(project)
        render_site(blueprint, tmp_path / "out", lean_root=project, repository_url=_REPOSITORY, ref=ref)
        files = _committed(project, ref, "blueprint/")
    else:
        render_site(blueprint, tmp_path / "out", lean_root=project)
        files = [path.relative_to(blueprint).as_posix() for path in blueprint.rglob("*") if path.is_file()]

    manifest = (tmp_path / "out" / PUBLICATION_MANIFEST).read_text(encoding="utf-8")
    inventory = json.loads(manifest)["inventory"]
    assert inventory["basis"] == basis
    assert {key: reason for key, reason in inventory["omitted"].items() if key.startswith("links/")} == {
        "links/mathlib/_defaults.json": "graph-input",
        "links/mathlib/roadmap/drafts": "unpublished",
        "links/mathlib/templates": "mkdocs-excluded",
        "links/roadmap/_defaults.json": "graph-input",
        "links/roadmap/base.jsonl": "graph-input",
        "links/roadmap/drafts": "unpublished",
        "links/roadmap/top.jsonl": "graph-input",
        "links/templates": "mkdocs-excluded",
    }
    assert "secret" not in manifest
    _accounts_once(inventory, files)


@pytest.mark.parametrize("basis", ["capture", "commit"])
def test_an_unpublished_folders_node_id_cards_are_one_inventory_key(tmp_path: Path, basis: str) -> None:
    """A card under a node id is kept below readbacks/ as its article is below roadmap/, so the inventory keys
    an unpublished folder's cards by that place alone, as it keys the folder."""
    project = _project(tmp_path)
    blueprint = project / "blueprint"
    for name, data in {
        "roadmap/drafts/README.md": b"---\npublished: false\n---\n\n# Drafts\n",
        "roadmap/drafts/secret-lemma.md": b"# Secret lemma\n",
        "readbacks/drafts/secret-lemma/Secret.lemma.md": b"Testimony.\n",
    }.items():
        (blueprint / name).parent.mkdir(parents=True, exist_ok=True)
        (blueprint / name).write_bytes(data)

    if basis == "commit":
        ref = _commit_project(project)
        render_site(blueprint, tmp_path / "out", lean_root=project, repository_url=_REPOSITORY, ref=ref)
        files = _committed(project, ref, "blueprint/")
    else:
        render_site(blueprint, tmp_path / "out", lean_root=project)
        files = [path.relative_to(blueprint).as_posix() for path in blueprint.rglob("*") if path.is_file()]

    manifest = (tmp_path / "out" / PUBLICATION_MANIFEST).read_text(encoding="utf-8")
    inventory = json.loads(manifest)["inventory"]
    assert {key: reason for key, reason in inventory["omitted"].items() if key.startswith("readbacks/")} == {
        "readbacks/drafts": "unpublished",
    }
    assert "secret" not in manifest.casefold()
    _accounts_once(inventory, files)


def _committed(root: Path, ref: str, prefix: str = "") -> list[str]:
    listed = subprocess.run(
        ["git", "ls-tree", "-r", "-z", "--name-only", "--full-tree", ref], cwd=root, capture_output=True, check=True
    ).stdout.decode()
    return [name.removeprefix(prefix) for name in listed.split("\0") if name and name.startswith(prefix)]


def test_publication_json_lists_every_file_the_verified_commit_holds(tmp_path: Path) -> None:
    """With a verified commit, the inventory is that commit's files, a hidden
    or unpublished folder, below sources/ too, or a top-level templates/, as
    one key that names nothing in it; a source note and its image are
    published, and a scan or a note that is not UTF-8, which the site links in
    the repository, names its URL there (#593, #670)."""
    project = _with_source_notes(tmp_path)
    blueprint = project / "blueprint"
    for name, data in {
        ".implementation-notes/plan.md": b"# Note\n",
        "sources/.draft.md": b"# Note\n",
        "sources/figure.png": b"\x89PNG\r\n\x1a\n",
        "sources/scan.pdf": b"%PDF-1.4\n",
        "sources/private/README.md": b"---\npublished: false\n---\n\n# Private\n",
        "sources/private/letter.md": b"# Letter\n",
        "sources/legacy.md": b"# Legacy \xff\n",
        "figures/old.png": b"# Note\n",
        "roadmap/drafts/README.md": b"---\npublished: false\n---\n\n# Drafts\n",
        "roadmap/drafts/private-idea.md": b"# Private idea\n",
        "roadmap/drafts/inner/README.md": b"---\npublished: false\n---\n\n# Inner\n",
        "dependencies.md": b"# Stale\n",
        "graph.html": b"<p>Stale</p>\n",
        "templates/daily/note.md": b"# {{date}}\n",
    }.items():
        (blueprint / name).parent.mkdir(parents=True, exist_ok=True)
        (blueprint / name).write_bytes(data)
    ref = _commit_project(project)
    # Deleted since the commit: render never read it.
    (blueprint / "figures/old.png").unlink()

    render_site(blueprint, tmp_path / "out", lean_root=project, repository_url=_REPOSITORY, ref=ref)

    manifest = (tmp_path / "out" / PUBLICATION_MANIFEST).read_text(encoding="utf-8")
    inventory = json.loads(manifest)["inventory"]
    assert inventory["basis"] == "commit"
    assert inventory["linked"] == {
        name: f"{_REPOSITORY}/blob/{ref}/blueprint/{name}" for name in ("sources/legacy.md", "sources/scan.pdf")
    }
    assert inventory["omitted"] == {
        ".implementation-notes": "hidden",
        "dependencies.md": "generated",
        "figures/old.png": "not-captured",
        "graph.html": "generated",
        **_PROJECT_ANNOTATIONS,
        "roadmap/drafts": "unpublished",
        "sources/.draft.md": "hidden",
        "sources/private": "unpublished",
        "templates": "mkdocs-excluded",
    }
    assert inventory["published"]["roadmap/top.md"] == "wiki/index.html#top"
    assert inventory["published"]["sources/paper.md"] == "sources/paper.html"
    assert inventory["published"]["sources/figure.png"] == "sources/figure.png"
    assert "private-idea" not in manifest and "letter" not in manifest
    _accounts_once(inventory, _committed(project, ref, "blueprint/"))


def test_publication_json_lists_the_commit_of_a_blueprint_at_the_top_level(tmp_path: Path) -> None:
    """A blueprint that is its own repository: Git's names have no folder to strip."""
    project = _project(tmp_path)
    blueprint = project / "blueprint"
    (blueprint / ".gitignore").write_text("*.olean\n", encoding="utf-8")
    (project / "Project").rename(blueprint / "Project")
    (blueprint / "vendored").mkdir()
    subprocess.run(["git", "init", "-q"], cwd=blueprint, check=True)
    # A submodule's commit is not a file of this repository.
    gitlink = f"160000,{'1' * 40},vendored"
    subprocess.run(["git", "update-index", "--add", "--cacheinfo", gitlink], cwd=blueprint, check=True)
    ref = _git_commit(blueprint, "fixture")

    render_site(blueprint, tmp_path / "out", lean_root=blueprint, repository_url=_REPOSITORY, ref=ref)

    inventory = json.loads((tmp_path / "out" / PUBLICATION_MANIFEST).read_text(encoding="utf-8"))["inventory"]
    assert inventory["basis"] == "commit"
    assert inventory["omitted"] == {".gitignore": "hidden", **_PROJECT_ANNOTATIONS}
    assert inventory["published"]["Project/Basic.lean"] == "Project/Basic.lean"
    files = [name for name in _committed(blueprint, ref) if name != "vendored"]
    _accounts_once(inventory, files)
    assert repository_module.tracked_files(blueprint, ref, blueprint) == sorted(files)


def test_publication_json_keys_a_commit_by_the_names_git_gives(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """macOS Git lists a name decomposed on disk in its composed form: the
    inventory takes Git's spelling and lists the file, or its unpublished
    folder, once. With no listing, or a blueprint the commit lacks, the
    inventory is the capture's."""
    project = _project(tmp_path)
    blueprint = project / "blueprint"
    figure = unicodedata.normalize("NFD", "figures/caf\u00e9.png")
    drafts = unicodedata.normalize("NFD", "roadmap/br\u00fblons")
    for name, data in {
        figure: b"\x89PNG\r\n\x1a\n",
        f"{drafts}/README.md": b"---\npublished: false\n---\n\n# Drafts\n",
        f"{drafts}/idea.md": b"# Idea\n",
    }.items():
        (blueprint / name).parent.mkdir(parents=True, exist_ok=True)
        (blueprint / name).write_bytes(data)
    ref = _commit_project(project)
    listed = repository_module.tracked_files
    monkeypatch.setattr(
        render_module,
        "tracked_files",
        lambda *args: [unicodedata.normalize("NFC", name) for name in listed(*args)],
    )

    def inventory() -> dict:
        render_site(blueprint, tmp_path / "out", lean_root=project, repository_url=_REPOSITORY, ref=ref)
        return json.loads((tmp_path / "out" / PUBLICATION_MANIFEST).read_text(encoding="utf-8"))["inventory"]

    composed = inventory()
    assert composed["published"]["figures/caf\u00e9.png"] == "figures/cafe%CC%81.png"
    assert composed["omitted"] == {"roadmap/br\u00fblons": "unpublished", **_PROJECT_ANNOTATIONS}
    _accounts_once(composed, [unicodedata.normalize("NFC", name) for name in _committed(project, ref, "blueprint/")])

    monkeypatch.setattr(render_module, "tracked_files", lambda *_args: None)
    assert inventory()["basis"] == "capture"
    monkeypatch.setattr(render_module, "tracked_files", listed)
    (blueprint / "roadmap" / "top.md").write_text("# Top\n\nEdited since the commit.\n", encoding="utf-8")
    assert inventory()["basis"] == "capture"


def test_publication_revision_frames_binary_paths_and_contents() -> None:
    def snapshot(files: tuple[tuple[str, bytes], ...]):
        return TreeSnapshot(
            directories=("",),
            files=files,
            symlinks=(),
            special=(),
            omitted=(),
            identities=(),
        )

    combined = snapshot((("a", b"x\0b\0y"),))
    split = snapshot((("a", b"x"), ("b", b"y")))

    assert render_module._source_revision(combined) != render_module._source_revision(split)


def test_render_uses_one_capture_when_authored_sources_change_and_restore(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    project = _project(tmp_path)
    blueprint = project / "blueprint"
    overview = blueprint / "README.md"
    original = overview.read_bytes()
    output = tmp_path / "out"
    original_write = render_module._write_publication_manifest
    original_graph_pages = render_module.graph_pages.write_graph_pages
    changed = False

    def write_manifest(*args, **kwargs) -> None:
        nonlocal changed
        original_write(*args, **kwargs)
        if not changed:  # the first write, before any page exists
            changed = True
            overview.write_bytes(original + b"\nTRANSIENT_ABA\n")

    def write_graph_pages(*args, **kwargs):
        overview.write_bytes(original)
        return original_graph_pages(*args, **kwargs)

    monkeypatch.setattr(render_module, "_write_publication_manifest", write_manifest)
    monkeypatch.setattr(render_module.graph_pages, "write_graph_pages", write_graph_pages)

    render_site(blueprint, output, lean_root=project)

    assert b"TRANSIENT_ABA" not in (output / "README.md").read_bytes()
    manifest = json.loads((output / PUBLICATION_MANIFEST).read_text(encoding="utf-8"))
    assert manifest["source_revision"] == publication_source_revision(blueprint)


def test_the_source_revision_of_a_blueprint_behind_a_link_that_cannot_be_read_is_its_own(
    tmp_path: Path, unreadable_link: Callable[[Path, Path | str], None]
) -> None:
    (tmp_path / "real/blueprint/roadmap").mkdir(parents=True)
    (tmp_path / "real/blueprint/roadmap/README.md").write_bytes(b"# Roadmap\n")
    unreadable_link(tmp_path / "via", tmp_path / "real")

    assert publication_source_revision(tmp_path / "via/blueprint") == publication_source_revision(
        tmp_path / "real/blueprint"
    )


@pytest.mark.parametrize("through_the_link", [True, False], ids=["lean-root-through-the-link", "lean-root-as-itself"])
def test_a_site_rendered_through_a_link_that_cannot_be_read_keeps_its_source_links(
    tmp_path: Path, unreadable_link: Callable[[Path, Path | str], None], through_the_link: bool
) -> None:
    # The blueprint and the Lean root are compared by spelling, so they resolve alike.
    repo = tmp_path / "real" / "repo"
    (repo / "docs").mkdir(parents=True)
    _project(repo / "docs")
    ref = _commit_project(repo)
    unreadable_link(tmp_path / "via", tmp_path / "real")
    via_repo = tmp_path / "via" / "repo"

    render_site(
        via_repo / "docs" / "project" / "blueprint",
        tmp_path / "out",
        lean_root=via_repo if through_the_link else repo,
        repository_url="https://github.com/owner/repo",
        ref=ref,
    )

    pages = "".join(page.read_text(encoding="utf-8") for page in sorted((tmp_path / "out").rglob("*.md")))
    assert f"blob/{ref}/docs/project/blueprint/" in pages


def test_an_output_holding_a_blueprint_behind_a_link_that_cannot_be_read_is_refused(
    tmp_path: Path, unreadable_link: Callable[[Path, Path | str], None]
) -> None:
    _project(tmp_path / "real")
    unreadable_link(tmp_path / "via", tmp_path / "real")
    project = tmp_path / "via" / "project"

    with pytest.raises(PublicationError, match="must be disjoint"):
        render_site(project / "blueprint", project)


def test_the_source_revision_of_a_fixed_blueprint_is_pinned(tmp_path: Path) -> None:
    """Every site's publication.json records this hash, so a framing change would change them all."""
    (tmp_path / "blueprint/roadmap").mkdir(parents=True)
    (tmp_path / "blueprint/roadmap/README.md").write_bytes(b"# Roadmap\n")

    assert publication_source_revision(tmp_path / "blueprint") == (
        "04080a4d2406a4444f585fca13b3006f0e670e2ed699911595417c0e83da3e4b"
    )


def test_manifest_records_machine_checkable_coverage_aggregates(tmp_path: Path) -> None:
    project = _project(tmp_path)
    coverage = project / "blueprint/coverage/README.md"
    coverage.write_text(
        "# Coverage\n\n"
        "| Area | Coverage | Evidence |\n"
        "| --- | --- | --- |\n"
        "| Main result | DECOMPOSED | [Roadmap](../roadmap/README.md) |\n"
        "| Corollaries | MAPPED | Source audit pending |\n"
        "| Experiments | OUT | Narrative only |\n",
        encoding="utf-8",
    )
    output = tmp_path / "out"

    render_site(project / "blueprint", output, lean_root=project)

    manifest = json.loads((output / PUBLICATION_MANIFEST).read_text(encoding="utf-8"))
    assert manifest["coverage"] == {
        "complete": False,
        "counts": {
            "DECOMPOSED": 1,
            "DEFERRED": 0,
            "INVENTORIED": 0,
            "MAPPED": 1,
            "OUT": 1,
        },
        "schema": "autoform-coverage/v2",
        "source_path": "coverage/README.md",
        "source_sha256": manifest["coverage"]["source_sha256"],
    }
    assert re.fullmatch(r"[0-9a-f]{64}", manifest["coverage"]["source_sha256"])


def test_render_rejects_invalid_coverage_before_touching_output(tmp_path: Path) -> None:
    project = _project(tmp_path)
    coverage = project / "blueprint/coverage/README.md"
    coverage.write_text("# Coverage\n\nNo table.\n", encoding="utf-8")
    output = tmp_path / "out"
    output.mkdir()
    sentinel = output / "keep.txt"
    sentinel.write_text("owned by user\n", encoding="utf-8")

    with pytest.raises(PublicationError, match="coverage contract has no"):
        render_site(project / "blueprint", output, lean_root=project)

    assert sentinel.read_text(encoding="utf-8") == "owned by user\n"
    assert not (output / PUBLICATION_MANIFEST).exists()


def test_render_refuses_decomposition_evidence_with_a_missing_anchor(tmp_path: Path) -> None:
    project = _project(tmp_path)
    coverage = project / "blueprint/coverage/README.md"
    coverage.write_text(
        "# Coverage\n\n"
        "| Area | Coverage | Evidence |\n"
        "| --- | --- | --- |\n"
        "| Main result | DECOMPOSED | [Results](../roadmap/README.md#absent-section) |\n",
        encoding="utf-8",
    )
    output = tmp_path / "out"

    with pytest.raises(PublicationError, match="fragment does not resolve"):
        render_site(project / "blueprint", output, lean_root=project)

    assert not (output / PUBLICATION_MANIFEST).exists()

    coverage.write_text(
        "# Coverage\n\n"
        "| Area | Coverage | Evidence |\n"
        "| --- | --- | --- |\n"
        "| Main result | DECOMPOSED | [Results](../roadmap/README.md#results) |\n",
        encoding="utf-8",
    )

    render_site(project / "blueprint", output, lean_root=project)

    manifest = json.loads((output / PUBLICATION_MANIFEST).read_text(encoding="utf-8"))
    assert manifest["coverage"]["complete"]


def _tree(root: Path) -> dict[str, bytes]:
    return {path.relative_to(root).as_posix(): path.read_bytes() for path in root.rglob("*") if path.is_file()}


_V2 = '{"complete": true, "schema": "autoform-publication/v2"}'


def _debris(parent: Path) -> list[Path]:
    return sorted(parent.glob(".autoform-publication-*"))


def _published(tmp_path: Path) -> tuple[Path, Path, dict[str, bytes]]:
    project = _project(tmp_path)
    output = tmp_path / "out"
    render_site(project / "blueprint", output, lean_root=project)
    return project, output, _tree(output)


def _manifest(output: Path, text: str) -> None:
    (output / PUBLICATION_MANIFEST).write_text(text, encoding="utf-8")


def _edit(path: Path, old: str, new: str) -> None:
    edit_annotated(path, old, new)


@pytest.mark.parametrize(
    ("tamper", "message"),
    [
        (lambda out: (out / "stale.txt").write_text("user\n"), "untracked or missing files: stale.txt"),
        (lambda out: (out / "README.md").write_text("edited\n"), "modified Autoform publication"),
        (lambda out: (out / "assets/empty").mkdir(), "untracked or missing directories"),
        (lambda out: _manifest(out, _V2), "file inventory"),
        (lambda out: _manifest(out, _V2.replace("v2", "v3")), "file inventory"),
        (lambda out: _manifest(out, _V2.replace("v2", "v1")), "legacy autoform-publication/v1 site at .* once"),
        (lambda out: _manifest(out, '{"complete": true, "schema": {"$ref": "v3"}}'), "non-Autoform output"),
    ],
)
def test_render_replaces_only_an_exact_owned_publication(tmp_path: Path, tamper, message: str) -> None:
    project, output, _site = _published(tmp_path)
    render_site(project / "blueprint", output, lean_root=project)
    tamper(output)
    before = _tree(output)

    with pytest.raises(PublicationError, match=message):
        render_site(project / "blueprint", output, lean_root=project)

    assert _tree(output) == before
    assert not _debris(tmp_path)


def test_render_says_when_the_explorer_replaces_an_authored_file(tmp_path: Path) -> None:
    """A blueprint file at a path the explorer writes is not published, and render says so."""
    project = _project(tmp_path)
    (project / "blueprint/dependencies.json").write_text('{"authored": true}\n', encoding="utf-8")
    script = project / "blueprint/javascripts/blueprint-dag.js"
    script.parent.mkdir()
    script.write_text("/* authored */\n", encoding="utf-8")
    out = tmp_path / "out"

    report = render_site(project / "blueprint", out, lean_root=project)

    assert [warning for warning in report.warnings if "dependency explorer" in warning] == [
        f"{path} is not published: the dependency explorer writes its own file there"
        for path in ("dependencies.json", "javascripts/blueprint-dag.js")
    ]
    assert json.loads((out / "dependencies.json").read_text(encoding="utf-8"))["schema"] == "autoform-dag-view/v2"
    assert "/* authored */" not in (out / "javascripts/blueprint-dag.js").read_text(encoding="utf-8")


@pytest.mark.parametrize(
    ("authored", "generated"),
    [
        ("dependencies/full.md", "dependencies/full.html"),
        ("dependencies/chapters/roadmap.md", "dependencies/chapters/roadmap.html"),
        ("dependencies/scopes/algebra/groups.md", "dependencies/scopes/algebra/groups.html"),
        ("dependencies/Full.md", "dependencies/full.html"),
        ("dependencies/full.markdown", "dependencies/full.html"),
        ("dependencies/map/README.md", "dependencies/map/index.html"),
        ("dependencies/map/index.md", "dependencies/map/index.html"),
        ("SUMMARY.md", "SUMMARY.md"),
        ("SUMMARY.markdown", "SUMMARY.md"),
    ],
)
def test_render_leaves_out_an_authored_page_where_it_writes_its_own(
    tmp_path: Path, authored: str, generated: str
) -> None:
    """A page MkDocs would publish where render writes a page of its own, or one
    a disk that ignores case writes render's page over, is left out with a
    warning. Render read its own page back as the author's and crashed, or lost
    the nav, and the strict build stopped on two pages at one URL (#671)."""
    project = _project(tmp_path)
    blueprint = project / "blueprint"
    groups = blueprint / "roadmap/algebra/groups"
    groups.mkdir(parents=True)
    (groups.parent / "README.md").write_text("# Algebra\n\n- [Groups](groups/README.md)\n", encoding="utf-8")
    (groups / "README.md").write_text("# Groups\n\n- [Lemma](lemma.md)\n", encoding="utf-8")
    write_annotated(groups / "lemma.md", "---\ndeclaration: lemma\n---\n\n# Lemma\n\nA lemma.\n")
    (blueprint / authored).parent.mkdir(parents=True, exist_ok=True)
    (blueprint / authored).write_text("# Mine\n\n- [A page of my own](README.md)\n", encoding="utf-8")
    warning = f"{authored}: autoform render writes {generated} itself, so the site leaves this page out; rename or move it"
    out = tmp_path / "out"

    report = render_site(blueprint, out, lean_root=project)

    assert [line for line in report.warnings if line.startswith(f"{authored}:")] == [warning]
    assert warning in render_module.publication_issues(load_graph(blueprint), blueprint)
    written = (out / generated).read_text(encoding="utf-8")
    assert "A page of my own" not in written
    # Compared by name, since a disk that ignores case finds render's page under the author's spelling.
    assert authored == generated or PurePosixPath(authored).name not in os.listdir(out / PurePosixPath(authored).parent)
    if generated == "SUMMARY.md":
        assert _literate_nav(written)
    manifest = json.loads((out / PUBLICATION_MANIFEST).read_text(encoding="utf-8"))
    assert manifest["inventory"]["omitted"][authored] == "generated"


def test_a_page_at_a_url_render_does_not_write_is_published(tmp_path: Path) -> None:
    """Under dependencies/ and elsewhere, a page MkDocs publishes at a URL of its own stays on the site (#671)."""
    project = _project(tmp_path)
    blueprint = project / "blueprint"
    pages = ("dependencies/README.md", "dependencies/map/readme.md", "dependencies/chapters/notes.md", "notes/SUMMARY.md")
    for page in pages:
        (blueprint / page).parent.mkdir(parents=True, exist_ok=True)
        (blueprint / page).write_text("# Mine\n", encoding="utf-8")

    report = render_site(blueprint, tmp_path / "out", lean_root=project)

    published = json.loads((tmp_path / "out" / PUBLICATION_MANIFEST).read_text(encoding="utf-8"))["inventory"]["published"]
    assert all(page in published for page in pages)
    # MkDocs builds readme.md at readme.html: only a page named exactly README is the folder's index.
    assert published["dependencies/map/readme.md"] == "dependencies/map/readme.html"
    assert not [warning for warning in report.warnings if warning.startswith(pages)]


def test_a_page_at_the_roadmap_url_is_left_out_when_render_writes_that_page(tmp_path: Path) -> None:
    """With no roadmap/README.md, render writes the roadmap's page itself, so a page at its URL is left out too."""
    project = _project(tmp_path)
    blueprint = project / "blueprint"
    (blueprint / "roadmap/README.md").unlink()
    (blueprint / "roadmap/README.markdown").write_text("# Mine\n\nA page of my own.\n", encoding="utf-8")
    warning = (
        "roadmap/README.markdown: autoform render writes roadmap/README.md itself, so the site leaves this page out; "
        "rename or move it"
    )
    out = tmp_path / "out"

    report = render_site(blueprint, out, lean_root=project)

    assert [line for line in report.warnings if line.startswith("roadmap/README.markdown:")] == [warning]
    assert warning in render_module.publication_issues(load_graph(blueprint), blueprint)
    assert "A page of my own" not in (out / "wiki/README.md").read_text(encoding="utf-8")
    assert "README.markdown" not in os.listdir(out / "wiki")


def test_a_page_url_is_where_mkdocs_publishes_the_page() -> None:
    """Only a page spelled exactly README is its folder's index, and only pages are matched (#671)."""
    assert site_files_module._page_url("dependencies/map/README.md") == "dependencies/map/index"
    assert site_files_module._page_url("dependencies/map/readme.md") == "dependencies/map/readme"
    assert site_files_module._page_url("dependencies/Full.markdown") == "dependencies/full"
    assert site_files_module._page_url("SUMMARY.html") is None
    assert site_files_module._page_url("dependencies/map/index.html", (".html",)) == "dependencies/map/index"
    assert site_files_module._page_url("dependencies/map/README.html", (".html",)) == "dependencies/map/readme"
    # Folded as capture folds names, so an NFD spelling meets render's NFC one.
    assert site_files_module._page_url(unicodedata.normalize("NFD", "dependencies/chapters/Übersicht.md")) == (
        "dependencies/chapters/übersicht"
    )


def test_a_link_to_a_page_render_writes_spelled_in_another_case_keeps_only_its_text(tmp_path: Path) -> None:
    """The site leaves dependencies/Full.md out, so a strict build would find a link to it missing. A link to the
    old dependency page goes where its stub sends readers."""
    project = _project(tmp_path)
    blueprint = project / "blueprint"
    (blueprint / "dependencies").mkdir()
    (blueprint / "dependencies/Full.md").write_text("# Mine\n", encoding="utf-8")
    (blueprint / "notes.md").write_text(
        "# Notes\n\nSee [my page](dependencies/Full.md) and [the graph](dependencies/full.md).\n", encoding="utf-8"
    )
    out = tmp_path / "out"

    render_site(blueprint, out, lean_root=project)

    assert "See my page and [the graph](wiki/README.md)." in (out / "notes.md").read_text(encoding="utf-8")


def test_a_file_render_writes_spelled_in_another_case_is_left_out(tmp_path: Path) -> None:
    """A disk that ignores case would write render's dependencies/chapters/roadmap.json
    over the vault's Roadmap.json, so the site leaves the vault's out, as it
    leaves out a page at the URL of one render writes, and a link to it keeps
    only its text (#724)."""
    project = _project(tmp_path)
    blueprint = project / "blueprint"
    (blueprint / "dependencies/chapters").mkdir(parents=True)
    (blueprint / "dependencies/chapters/Roadmap.json").write_text('{"authored": true}\n', encoding="utf-8")
    (blueprint / "notes.md").write_text(
        "# Notes\n\nSee [my data](dependencies/chapters/Roadmap.json).\n", encoding="utf-8"
    )
    warning = (
        "dependencies/chapters/Roadmap.json: autoform render writes dependencies/chapters/roadmap.json itself, so "
        "the site leaves this file out; rename or move it"
    )
    out = tmp_path / "out"

    report = render_site(blueprint, out, lean_root=project)

    assert warning in report.warnings
    assert warning in render_module.publication_issues(load_graph(blueprint), blueprint)
    inventory = json.loads((out / PUBLICATION_MANIFEST).read_text(encoding="utf-8"))["inventory"]
    assert inventory["omitted"]["dependencies/chapters/Roadmap.json"] == "generated"
    assert "dependencies/chapters/Roadmap.json" not in inventory["published"]
    assert "Roadmap.json" not in os.listdir(out / "dependencies/chapters")
    assert "authored" not in (out / "dependencies/chapters/roadmap.json").read_text(encoding="utf-8")
    assert "See my data." in (out / "notes.md").read_text(encoding="utf-8")


def test_render_replaces_an_exact_v2_publication(tmp_path: Path) -> None:
    """A v2 site records the same file inventory, so render checks and replaces it like a v3 one."""
    project, output, _site = _published(tmp_path)
    manifest = json.loads((output / PUBLICATION_MANIFEST).read_text(encoding="utf-8"))
    _manifest(output, json.dumps({**manifest, "schema": "autoform-publication/v2"}))

    render_site(project / "blueprint", output, lean_root=project)

    replaced = json.loads((output / PUBLICATION_MANIFEST).read_text(encoding="utf-8"))
    assert replaced["schema"] == "autoform-publication/v3"
    assert not _debris(tmp_path)


def test_render_refuses_to_overwrite_an_unowned_directory(tmp_path: Path) -> None:
    project = _project(tmp_path)
    output = tmp_path / "out"
    output.mkdir()
    sentinel = output / "keep.txt"
    sentinel.write_text("user data\n", encoding="utf-8")

    with pytest.raises(PublicationError, match="non-Autoform output directory"):
        render_site(project / "blueprint", output, lean_root=project)

    assert sentinel.read_text(encoding="utf-8") == "user data\n"


def test_render_refuses_an_output_symlink(tmp_path: Path) -> None:
    project = _project(tmp_path)
    target = tmp_path / "target"
    target.mkdir()
    sentinel = target / "keep.txt"
    sentinel.write_text("user data\n", encoding="utf-8")
    output = tmp_path / "out"
    output.symlink_to(target, target_is_directory=True)

    with pytest.raises(PublicationError, match="symlink output directory"):
        render_site(project / "blueprint", output, lean_root=project)

    assert sentinel.read_text(encoding="utf-8") == "user data\n"


def test_render_rejects_symlinks_before_cleaning_an_existing_site(tmp_path: Path) -> None:
    project = _project(tmp_path)
    outside = tmp_path / "private.md"
    outside.write_text("secret\n", encoding="utf-8")
    (project / "blueprint" / "linked.md").symlink_to(outside)
    output = tmp_path / "out"
    output.mkdir()
    sentinel = output / "existing.txt"
    sentinel.write_text("keep\n", encoding="utf-8")

    with pytest.raises(PublicationError, match="refusing symlink.*linked.md"):
        render_site(project / "blueprint", output, lean_root=project)

    assert sentinel.read_text(encoding="utf-8") == "keep\n"


@pytest.mark.parametrize(
    "relative",
    ("task_queue.json", ".autoform/agents_status.json", "sources/dispatcher.log", ".env.local"),
)
def test_render_rejects_operational_or_sensitive_inputs(
    tmp_path: Path, relative: str
) -> None:
    project = _project(tmp_path)
    local = project / "blueprint" / relative
    local.parent.mkdir(parents=True, exist_ok=True)
    local.write_text("private\n", encoding="utf-8")

    with pytest.raises(PublicationError, match="local or sensitive.*" + re.escape(relative)):
        render_site(project / "blueprint", tmp_path / "out", lean_root=project)


def test_render_omits_benign_hidden_files(tmp_path: Path) -> None:
    project = _project(tmp_path)
    (project / "blueprint/.gitignore").write_text("site/\n", encoding="utf-8")

    render_site(project / "blueprint", tmp_path / "out", lean_root=project)

    assert not (tmp_path / "out/.gitignore").exists()


def test_implementation_notes_stay_out_of_the_published_wiki(tmp_path: Path) -> None:
    """Notes are for the next worker, not the reader.

    Editing them changes nothing a reader can see, so it must not mark the
    published site stale either.
    """
    project = _project(tmp_path)
    blueprint = project / "blueprint"
    article_id = "af_0123456789abcdef01234567"
    top = blueprint / "roadmap/top.md"
    write_annotated(
        top,
        top.read_text(encoding="utf-8").replace(
            "---\n", f"---\narticle_id: {article_id}\n", 1
        ),
    )
    before = publication_source_revision(blueprint)
    (blueprint / "agents.md").write_text("# Agents in the source material\n", encoding="utf-8")
    with_public_page = publication_source_revision(blueprint)
    assert with_public_page != before
    notes = blueprint / ".implementation-notes"
    notes.mkdir()
    (notes / f"{article_id}.md").write_text("Mathlib gap.\n", encoding="utf-8")

    render_site(blueprint, tmp_path / "out", lean_root=project)

    assert not (tmp_path / "out/.implementation-notes").exists()
    assert (tmp_path / "out/agents.md").is_file()
    assert ".implementation-notes" not in (tmp_path / "out/structure.html").read_text(
        encoding="utf-8"
    )
    assert publication_source_revision(blueprint) == with_public_page


def test_an_orphaned_implementation_note_does_not_stop_the_render(tmp_path: Path) -> None:
    """Render reads a copy without hidden files; check warns about the note."""
    project = _project(tmp_path)
    blueprint = project / "blueprint"
    notes = blueprint / ".implementation-notes"
    notes.mkdir()
    (notes / "af_0123456789abcdef01234567.md").write_text("Mathlib gap.\n", encoding="utf-8")

    render_site(blueprint, tmp_path / "out", lean_root=project)

    assert not any(b"Mathlib gap." in path.read_bytes() for path in (tmp_path / "out").rglob("*") if path.is_file())


@pytest.mark.parametrize(
    ("remote", "expected"),
    [
        ("git@github.com:owner/repo.git", "https://github.com/owner/repo"),
        ("https://github.com/owner/repo.git", "https://github.com/owner/repo"),
        ("https://github.com/owner/repo/", "https://github.com/owner/repo"),
        ("ssh://git@github.com/owner/repo.git", "https://github.com/owner/repo"),
        ("https://user:secret@github.com/owner/repo.git", None),
        ("https://ci:token@git.example.com:8443/group/repo.git", None),
        ("https://github.com/owner/repo.git?access_token=secret", None),
        ("https://github.com/owner/repo.git#secret", None),
        ("/local/path", None),
    ],
)
def test_git_remotes_normalize_to_web_urls(remote: str, expected: str | None) -> None:
    assert _normalize_remote(remote) == expected


def _with_source_notes(tmp_path: Path) -> Path:
    """A project whose `## Sources` list cites a note under `blueprint/sources`."""
    project = _project(tmp_path)
    sources = project / "blueprint" / "sources"
    sources.mkdir()
    (sources / "paper.md").write_text(
        "---\n---\n\n# Paper\n\nTranscribed statements from the paper.\n", encoding="utf-8"
    )
    write_annotated(
        project / "blueprint" / "roadmap" / "top.md",
        "---\ndeclaration: theorem\nstatement: formalized\nproof: formalized\n"
        "lean: Project.top\n---\n\n"
        "# Top\n\nThe main result.\n\n## Sources\n\n"
        "- [Paper](../sources/paper.md#lemma-3)\n\n"
        "## Depends on\n\n- [Base](base.md)\n",
    )
    return project


def test_source_notes_are_pages_and_their_scans_stay_in_the_repository(tmp_path: Path) -> None:
    """A `## Sources` entry opens its note on the site (#593). The note and the
    images it shows are published; its scans and data are reached at the
    verified commit, so the site does not mirror them."""
    project = _with_source_notes(tmp_path)
    sources = project / "blueprint/sources"
    (sources / "scan.pdf").write_bytes(b"%PDF-1.4\n")
    (sources / "figure.png").write_bytes(b"\x89PNG\r\n\x1a\n")
    _edit(sources / "paper.md", "Transcribed statements from the paper.", "From the [scan](scan.pdf): ![A figure](figure.png)")
    ref = _commit_project(project)
    out = tmp_path / "out"

    render_site(project / "blueprint", out, lean_root=project, repository_url=_REPOSITORY, ref=ref)

    assert sorted(path.name for path in (out / "sources").iterdir()) == ["figure.png", "paper.md"]
    chapter = (out / "wiki/README.md").read_text(encoding="utf-8")
    assert "](../sources/paper.md#lemma-3)" in chapter
    assert "/blueprint/sources/paper.md" not in chapter
    note = (out / "sources/paper.md").read_text(encoding="utf-8")
    assert f"From the [scan]({_REPOSITORY}/blob/{ref}/blueprint/sources/scan.pdf): ![A figure](figure.png)" in note


def _cited_by(note: Path) -> object:
    """The Cited by section a rendered note ends with, as the site converts it."""
    text = note.read_text(encoding="utf-8")
    section = text[text.index("## Cited by") :].split("\n\n\n", 1)[0]
    return html5lib.parse(site_converter().convert(section), treebuilder="etree", namespaceHTMLElements=False)


def _items(tree: object) -> list[str]:
    """Each list item's own line, as a reader sees it, and where its first link goes."""
    return [
        " ".join(((item.text or "") + "".join("".join(child.itertext()) + (child.tail or "") for child in item
                  if child.tag != "ul")).split()) + " -> " + next(item.iter("a")).get("href")
        for item in tree.iter("li")
    ]


def test_a_source_note_ends_with_the_articles_that_cite_it_by_the_heading_they_name(tmp_path: Path) -> None:
    """A note's page lists each article whose `## Sources` links it, under the heading the link names, in the
    page's order, after the articles that cite the note as a whole or name a heading it lacks, in the book's reading
    order, each with its links' labels as the locator. A note holding a `<`, published as HTML, still groups by its
    headings. One article's links to one place, however spelt, give one entry with each label. A chapter page, which
    lists its part's notes, is left out, and a note nothing cites ends as written (#593)."""
    project = _with_source_notes(tmp_path)
    blueprint = project / "blueprint"
    (blueprint / "sources/paper.md").write_text(
        "---\n---\n\n# Paper\n\nTranscribed statements.\n\n## Lemma 2\n\nA lemma.\n\n"
        "## Lemma 3\n\nWhen $a < b$, the map is open.\n",
        encoding="utf-8",
    )
    (blueprint / "sources/other.md").write_text("# Other\n\nNothing cites this.\n", encoding="utf-8")
    _edit(
        blueprint / "roadmap/top.md",
        "- [Paper](../sources/paper.md#lemma-3)",
        "- [Paper, Lemma 3 (p. 4)](../sources/paper.md#lemma-3)\n- [Stacks, tag 03H0](./../sources/paper.md#lemma-3)",
    )
    _edit(
        blueprint / "roadmap/base.md",
        "## Depends on\n",
        "## Sources\n\n- [The paper](../sources/paper.md)\n- [Paper, Lemma 3](../sources/paper.md#lemma-3)\n"
        "- [A heading it lacks](../sources/paper.md#lemma-9)\n\n## Depends on\n",
    )
    _edit(
        blueprint / "roadmap/README.md",
        "## Definitions\n",
        "## Sources\n\n- [Paper source notes](../sources/paper.md#lemma-2)\n\n## Definitions\n",
    )
    ref = _commit_project(project)
    out = tmp_path / "out"

    render_site(blueprint, out, lean_root=project, repository_url=_REPOSITORY, ref=ref)

    tree = _cited_by(out / "sources/paper.md")
    assert [" ".join("".join(p.itertext()).split()) for p in tree.iter("p")] == ["2 articles cite this note."]
    assert _items(tree) == [
        "Base: The paper; A heading it lacks -> ../wiki/README.md#base",
        "Lemma 3 -> #lemma-3",
        "Base: Paper, Lemma 3 -> ../wiki/README.md#base",
        "Top: Paper, Lemma 3 (p. 4); Stacks, tag 03H0 -> ../wiki/README.md#top",
    ]
    assert "Cited by" not in (out / "sources/other.md").read_text(encoding="utf-8")


def test_a_citations_title_and_label_reach_the_note_only_as_their_text(tmp_path: Path) -> None:
    """The Cited by section is written after the site's checks of each page, so a title and a label go into it only
    as the parts the site reads in them: each formula whole, as one formula, even with a backtick in its TeX; code as
    code; and the rest as text. Raw HTML, a span posing as a formula, code holding HTML and an image are text as
    typed, and add no element. A statement link's fragment reaches the site as written, and a target that names no
    file, as one holding a NUL, is passed over (#593)."""
    project = _with_source_notes(tmp_path)
    blueprint = project / "blueprint"
    (blueprint / "sources/paper.md").write_text(
        "# Paper\n\n## Lemma $x`y$\n\nText.\n\n## Lemma 4\n\nText.\n\n## Lemma 5\n\nText.\n", encoding="utf-8"
    )
    (blueprint / "sources/scan.pdf").write_bytes(b"%PDF-1.4\n")
    _edit(blueprint / "roadmap/top.md", "# Top", "# Top $a`b$ and *more*")
    _edit(
        blueprint / "roadmap/top.md",
        "- [Paper](../sources/paper.md#lemma-3)",
        "- [Tick, $c`d$ (p. 2)](../sources/paper.md#lemma-xy)\n"
        "- [The `<b>x</b>` case](../sources/paper.md#lemma-5)\n"
        '- [<span class="arithmatex"><script>alert(593)</script></span>](../sources/paper.md#lemma-4)\n'
        '- [<span class="arithmatex"><img src="scan.pdf"></span>](../sources/paper.md#lemma-5)\n'
        "- [![scan](../sources/scan.pdf)](../sources/paper.md)\n"
        "- [Bad](../sources/paper.md%00)",
    )
    write_annotated(
        blueprint / "roadmap/$n$-gons.md",
        "---\ndeclaration: def\n---\n\n# Gons\n\nPolygons.\n\n"
        "## Sources\n\n- [Gons, p. 9](../sources/paper.md#lemma-4)\n",
    )
    _edit(blueprint / "roadmap/README.md", "- [Top](top.md)\n", "- [Top](top.md)\n- [Gons](<$n$-gons.md>)\n")
    ref = _commit_project(project)
    out = tmp_path / "out"

    render_site(blueprint, out, lean_root=project, repository_url=_REPOSITORY, ref=ref)

    tree = _cited_by(out / "sources/paper.md")
    assert not [element for element in tree.iter() if element.tag in {"script", "img", "b"}]
    spans = [(span.attrib, list(span), "".join(span.itertext())) for span in tree.iter("span")]
    assert {text for _, _, text in spans} == {r"\(a`b\)", r"\(c`d\)", r"\(x`y\)"}
    assert all(attrib == {"class": "arithmatex"} and not children for attrib, children, _ in spans)
    assert ["".join(code.itertext()) for code in tree.iter("code")] == ["<b>x</b>"]
    assert _items(tree) == [
        r"Top \(a`b\) and more: ![scan](../sources/scan.pdf) -> ../wiki/README.md#top",
        r"Lemma \(x`y\) -> #lemma-xy",
        r"Top \(a`b\) and more: Tick, \(c`d\) (p. 2) -> ../wiki/README.md#top",
        "Lemma 4 -> #lemma-4",
        'Top \\(a`b\\) and more: <span class="arithmatex"><script>alert(593)</script></span>'
        " -> ../wiki/README.md#top",
        "Gons: Gons, p. 9 -> ../wiki/README.md#%24n%24-gons",
        "Lemma 5 -> #lemma-5",
        'Top \\(a`b\\) and more: The <b>x</b> case; <span class="arithmatex"><img src="scan.pdf"></span>'
        " -> ../wiki/README.md#top",
    ]


def test_render_and_check_without_site_warnings_print_every_site_warning(tmp_path: Path) -> None:
    """``check --no-site-warnings`` leaves the site's warnings to render, which
    reads the source notes too, now that they are pages (#593), so render
    prints every warning plain check gives here. Check reads sources/ as a
    render without repository links does, so only it would warn about a file
    there of a type the site leaves out, which render links at the commit."""
    project = _with_source_notes(tmp_path)
    blueprint = project / "blueprint"
    for page in (blueprint / "sources/paper.md", blueprint / "roadmap/README.md"):
        page.write_text(page.read_text(encoding="utf-8") + "\n<b>bold</b>\n", encoding="utf-8")
    ref = _commit_project(project)
    graph = load_graph(blueprint)

    report = render_site(
        blueprint, tmp_path / "out", lean_root=project, repository_url="https://github.com/owner/repo", ref=ref
    )
    issues = render_module.publication_issues(graph, blueprint)

    assert (tmp_path / "out/sources/paper.md").is_file()
    assert any(issue.startswith("sources/paper.md: ") for issue in report.warnings)
    assert any(issue.startswith("roadmap: ") for issue in report.warnings)
    assert [issue for issue in issues if issue not in report.warnings] == []


def test_a_quote_that_opens_a_title_on_the_site_is_a_warning_check_and_render_share(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """The site reads a quote in a link's destination as opening a title, as
    on trough's quotient-group page, so it links the address up to the quote
    and can hide later links in the title. Check and render name each such
    link, on an article and on a source note alike, and neither exit status
    changes: the page is published as written. A chapter's statement box
    ends the paragraph its slot line sat in, so the link above it takes in
    nothing below, and the item below it is read alone. A note's
    frontmatter is no page text. A chapter's line numbers and reference
    definitions are the page's. A slot line a comment joins text onto holds
    no statement, so it stays in its paragraph."""
    project = _with_source_notes(tmp_path)
    blueprint = project / "blueprint"
    _edit(
        blueprint / "roadmap/top.md",
        "The main result.",
        "The main result is the [first](https://x.org/#f') step,\nthen the [second](https://x.org/#g') one.",
    )
    _edit(
        blueprint / "roadmap/README.md",
        "- [Base](base.md)\n",
        "Intro [c](https://x.org/c'y) and\n- [Base](base.md) <!-- c\n--> then [d](https://x.org/d'w') end.\n",
    )
    _edit(
        blueprint / "roadmap/README.md",
        "## Results\n\n- [Top](top.md)\n",
        "## Results\n\n<!-- a note\nover two lines -->\n"
        "See [it](https://x.org/#i') and the [paper][p] and [that](https://x.org/#t') here.\n\n"
        "The last step is [the plan](https://x.org/#p'):\n- [Top](top.md)\n- [Other](https://x.org/#o'v')\n\n"
        "[p]: https://p.org/paper\n",
    )
    _edit(blueprint / "sources/paper.md", "---\n---\n", "---\nsummary: See [a](x'y) and [b](z'w').\n---\n")
    _edit(
        blueprint / "sources/paper.md",
        "Transcribed statements from the paper.",
        "See [the paper](https://example.org/paper'v2').",
    )
    warnings = [
        "roadmap: line 10: a quote in the destination of [c](…/c'y) opens a title on the site, so it links …/c and "
        "shows the text to line 12 as that link's title, hiding the links [Base] and [d]; put the destination in <…>, "
        "or write the quote as %27",
        "roadmap: line 18: a quote in the destination of [it](…#i') opens a title on the site, so it links …#i and "
        "shows the text to line 18 as that link's title, hiding the links [paper] and [that]; put the destination in "
        "<…>, or write the quote as %27",
        "roadmap: line 22: a quote in the destination of [Other](…#o'v') opens a title on the site, so it links "
        "…#o; put the destination in <…>, or write each quote as %27",
        "top: line 3: a quote in the destination of [first](…#f') opens a title on the site, so it links …#f and "
        "shows the text to line 4 as that link's title, hiding the link [second]; put the destination in <…>, or "
        "write the quote as %27",
        "sources/paper.md: line 7: a quote in the destination of [the paper](…/paper'v2') opens a title on the site, "
        "so it links …/paper; put the destination in <…>, or write each quote as %27",
    ]
    ref = _commit_project(project)

    report = render_site(blueprint, tmp_path / "out", lean_root=project, repository_url=_REPOSITORY, ref=ref)

    assert [warning for warning in report.warnings if "opens a title" in warning] == warnings
    issues = render_module.publication_issues(load_graph(blueprint), blueprint)
    assert [issue for issue in issues if "opens a title" in issue] == warnings
    assert "[first](https://x.org/#f') step," in (tmp_path / "out/wiki/README.md").read_text(encoding="utf-8")
    assert main(["check", str(blueprint)]) == 0
    printed = capsys.readouterr().out.splitlines()
    assert [line for line in printed if "opens a title" in line] == [f"warning: {warning}" for warning in warnings]


def test_a_slot_after_a_byte_order_mark_ends_its_list_as_a_statement(tmp_path: Path) -> None:
    """Render sets a statement on a chapter's first line, a slot after a
    byte-order mark, so the line indented below it is code on the site, not
    that list item's text, and its quote opens no title."""
    project = _project(tmp_path)
    blueprint = project / "blueprint"
    (blueprint / "roadmap/README.md").write_text(
        "\ufeff- [Base](base.md)\n    then [s](https://x.org/s'd') end.\n\n# Roadmap\n\n"
        "More [t](https://x.org/t'd') end.\n\n## Results\n\n- [Top](top.md)\n",
        encoding="utf-8",
    )

    issues = render_module.publication_issues(load_graph(blueprint), blueprint)

    assert [issue for issue in issues if "opens a title" in issue] == [
        "roadmap: line 6: a quote in the destination of [t](…/t'd') opens a title on the site, so it links …/t; put "
        "the destination in <…>, or write each quote as %27"
    ]


def test_a_fence_line_in_a_comment_leaves_the_links_after_it_rewritten(tmp_path: Path) -> None:
    """Issue #527: render read the commented fence line as an open fence and
    published the link below it as written, to a file the site leaves out."""
    project = _with_source_notes(tmp_path)
    (project / "blueprint/sources/scan.pdf").write_bytes(b"%PDF-1.4\n")
    readme = project / "blueprint/roadmap/README.md"
    readme.write_text(
        readme.read_text(encoding="utf-8") + "\n<!--\n```lean\n-->\n\nGrounded in [Scan](../sources/scan.pdf).\n",
        encoding="utf-8",
    )
    ref = _commit_project(project)
    out = tmp_path / "out"

    render_site(project / "blueprint", out, lean_root=project, repository_url="https://github.com/owner/repo", ref=ref)

    expected = f"Grounded in [Scan](https://github.com/owner/repo/blob/{ref}/blueprint/sources/scan.pdf)."
    assert expected in (out / "wiki/README.md").read_text(encoding="utf-8")


def test_a_comment_that_never_closes_leaves_the_code_after_it_as_typed(tmp_path: Path) -> None:
    """Review of #528: render read the rest of the page as comment and rewrote
    a link inside the code block, which the page shown as typed then displayed."""
    project = _with_source_notes(tmp_path)
    readme = project / "blueprint/roadmap/README.md"
    readme.write_text(
        readme.read_text(encoding="utf-8") + "\n<!-- note\n\n```text\nsee [Paper](../sources/paper.md)\n```\n",
        encoding="utf-8",
    )
    ref = _commit_project(project)
    out = tmp_path / "out"

    render_site(project / "blueprint", out, lean_root=project, repository_url="https://github.com/owner/repo", ref=ref)

    page = (out / "wiki/README.md").read_text(encoding="utf-8")
    assert "see [Paper](../sources/paper.md)" in page
    assert "see [Paper](https://" not in page


def test_a_comment_opener_in_code_leaves_a_later_code_block_as_typed(tmp_path: Path) -> None:
    """A review of #528 and #534: render read a `<!--` in a code span as a comment
    up to a later `-->` in another, and rewrote the link in the code block between."""
    project = _with_source_notes(tmp_path)
    readme = project / "blueprint/roadmap/README.md"
    readme.write_text(
        readme.read_text(encoding="utf-8")
        + "\nWrite `<!--` to open a comment.\n\n```text\nsee [Paper](../sources/paper.md)\n```\n\n"
        "Close it with `-->`.\n",
        encoding="utf-8",
    )
    ref = _commit_project(project)
    out = tmp_path / "out"

    render_site(project / "blueprint", out, lean_root=project, repository_url="https://github.com/owner/repo", ref=ref)

    page = (out / "wiki/README.md").read_text(encoding="utf-8")
    assert "see [Paper](../sources/paper.md)" in page
    assert "see [Paper](https://" not in page


def test_a_fence_between_comment_markers_in_code_that_never_closes_is_reported(tmp_path: Path) -> None:
    """Review of #542: check read the indented fence as inside a comment, render read it on to the end of the
    page, so the link after it was published as written, with no warning, and the strict build stopped there."""
    project = _with_source_notes(tmp_path)
    readme = project / "blueprint/roadmap/README.md"
    readme.write_text(
        readme.read_text(encoding="utf-8")
        + "\nWrite `<!--` to open a comment.\n\n  ```\nsee [Paper](../sources/paper.md)\n\nClose it with `-->`.\n",
        encoding="utf-8",
    )
    ref = _commit_project(project)
    out = tmp_path / "out"

    report = render_site(
        project / "blueprint", out, lean_root=project, repository_url="https://github.com/owner/repo", ref=ref
    )

    assert any("code fence is not closed" in warning for warning in report.warnings)
    assert '<pre class="bp-as-typed">' in (out / "wiki/README.md").read_text(encoding="utf-8")


def test_a_backtick_in_the_frontmatter_leaves_the_links_after_a_comment_rewritten(tmp_path: Path) -> None:
    """Review of #542: render paired a backtick run in the frontmatter with one in a comment, so the comment's
    fence line hid the rest of the page and the link below it was published as written."""
    project = _with_source_notes(tmp_path)
    (project / "blueprint/sources/scan.pdf").write_bytes(b"%PDF-1.4\n")
    readme = project / "blueprint/roadmap/README.md"
    written = readme.read_text(encoding="utf-8")
    readme.write_text(
        written.replace("---\n---\n\n", "---\n# use ``` here\n---\n<!--\n```\n-->\n", 1)
        + "\nGrounded in [Scan](../sources/scan.pdf).\n",
        encoding="utf-8",
    )
    ref = _commit_project(project)
    out = tmp_path / "out"

    render_site(project / "blueprint", out, lean_root=project, repository_url="https://github.com/owner/repo", ref=ref)

    expected = f"Grounded in [Scan](https://github.com/owner/repo/blob/{ref}/blueprint/sources/scan.pdf)."
    assert expected in (out / "wiki/README.md").read_text(encoding="utf-8")


def test_source_notes_stay_published_when_there_is_nowhere_to_send_readers(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Without repository coordinates, dropping the scans would strand the links."""
    # An empty argument falls through to detection, and detection reads the
    # Actions environment, so on CI this test would otherwise be handed the
    # coordinates it is meant to be doing without.
    for variable in ("GITHUB_REPOSITORY", "GITHUB_SERVER_URL", "GITHUB_SHA"):
        monkeypatch.delenv(variable, raising=False)
    project = _with_source_notes(tmp_path)
    (project / "blueprint/sources/scan.pdf").write_bytes(b"%PDF-1.4\n")
    out = tmp_path / "out"

    render_site(project / "blueprint", out, lean_root=project, repository_url="", ref="")

    assert (out / "sources/paper.md").is_file() and (out / "sources/scan.pdf").is_file()
    assert "github.com" not in (out / "wiki/README.md").read_text(encoding="utf-8")


def test_a_published_link_out_of_the_blueprint_keeps_only_its_text(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """The site holds only the blueprint, so the link could only dangle.

    Source notes are pages of the site, and they often cite Lean files beside
    the blueprint. MkDocs reported each such link as missing, which failed a
    strict build.
    """
    for variable in ("GITHUB_REPOSITORY", "GITHUB_SERVER_URL", "GITHUB_SHA"):
        monkeypatch.delenv(variable, raising=False)
    project = _with_source_notes(tmp_path)
    paper = project / "blueprint" / "sources" / "paper.md"
    paper.write_text(
        paper.read_text(encoding="utf-8")
        + "\nEvidence on $[0,1]$: [Top.lean](../../Project/Top.lean#L5) and [`Lean`](../../lean/) for [Top](../roadmap/top.md).\n",
        encoding="utf-8",
    )
    out = tmp_path / "out"

    render_site(project / "blueprint", out, lean_root=project, repository_url="", ref="")

    published = (out / "sources/paper.md").read_text(encoding="utf-8")
    assert "Evidence on $[0,1]$: Top.lean and `Lean` for [Top](" in published
    assert "../../Project/Top.lean" not in published
    assert "../../lean/" not in published


def test_a_bracket_in_the_text_does_not_widen_a_link(tmp_path: Path) -> None:
    """A link label could reach back to an earlier "[" on its line, so an image
    after a citation was published as text, and a dropped link's half-open
    interval lost its own bracket instead of the link's. Links are read as the
    site reads them: a label's brackets come in pairs; code, math and escaped
    brackets hold no link syntax; and an angle-bracketed target may hold spaces."""
    from autoform_cli.ui.page_links import _rewrite_links

    blueprint = tmp_path / "blueprint"
    kept = "Write `[Top](../../Project/Top.lean)` for a link.\n"
    text = kept + (
        # An image of a file outside the blueprint keeps only its text; one read
        # into a link from an earlier "[" would leave its own "![" behind.
        "See [1] and ![outside figure](../../figures/f.png) here.\n"
        "See [note ![fig](../../figures/f.png) too.\n"
        "Proof of [continuity on $[0,1)$](../../Project/Top.lean#L5).\n"
        "Cited in [Lemma [3]](../../Project/Top.lean).\n"
        "A [half-open \\[0,1) range](../../Project/Top.lean) here.\n"
        "Data in [the table](<../../data/a b.csv>).\n"
    )

    rewritten = _rewrite_links(
        text,
        source_dir=blueprint / "sources",
        page=tmp_path / "out/sources/paper.md",
        blueprint=blueprint,
        destination=tmp_path / "out",
        node_sources={},
        targets={},
    )

    assert rewritten == kept + (
        "See [1] and outside figure here.\n"
        "See [note fig too.\n"
        "Proof of continuity on $[0,1)$.\n"
        "Cited in Lemma [3].\n"
        "A half-open \\[0,1) range here.\n"
        "Data in the table.\n"
    )


def test_permalinks_are_relative_to_the_repository_not_the_vaults_parent(
    tmp_path: Path,
) -> None:
    """A blueprint at <repo>/docs/blueprint was described as <repo>/blueprint.

    Every generated permalink dropped the intermediate directory and 404'd.
    """
    repo = tmp_path / "repo"
    project = repo / "docs"
    project.mkdir(parents=True)
    inner = _project(project)  # writes into <repo>/docs/project/blueprint
    ref = _commit_project(repo)
    out = tmp_path / "out"

    render_site(
        inner / "blueprint",
        out,
        lean_root=repo,
        repository_url="https://github.com/owner/repo",
        ref=ref,
    )

    chapter = (out / "wiki/README.md").read_text(encoding="utf-8")
    assert f"blob/{ref}/docs/project/blueprint/roadmap/top.md" in chapter
    assert f"blob/{ref}/blueprint/roadmap/top.md" not in chapter


def _chapter_with(
    tmp_path: Path, text: str, *, sources: tuple[str, ...] = ("paper.pdf",), repository_url: str = _REPOSITORY
) -> tuple[str, str]:
    """Render `_project` with *text* after its chapter page's Markdown and each of *sources* in blueprint/sources/,
    from a commit when there is a *repository_url*; return the chapter page and the commit."""
    project = _project(tmp_path)
    for name in sources:
        (project / "blueprint/sources").mkdir(exist_ok=True)
        (project / "blueprint/sources" / name).write_text("---\n---\n\n# Paper\n", encoding="utf-8")
    roadmap = project / "blueprint/roadmap/README.md"
    roadmap.write_text(roadmap.read_text(encoding="utf-8") + text, encoding="utf-8")
    ref = _commit_project(project) if repository_url else ""

    render_site(project / "blueprint", tmp_path / "out", lean_root=project, repository_url=repository_url, ref=ref)

    return (tmp_path / "out/wiki/README.md").read_text(encoding="utf-8"), ref


def test_reference_style_links_are_rewritten_with_the_inline_ones(tmp_path: Path) -> None:
    """`[Paper][paper]` resolves through a definition the rewrite never saw.

    Only inline links were rewritten, so the definition kept naming a file the
    site leaves in the repository and the rendered link dangled. Placed on the
    chapter page, which is published as authored.
    """
    chapter, ref = _chapter_with(tmp_path, "\nGrounded in [Paper][paper].\n\n[paper]: ../sources/paper.pdf\n")

    assert f"[paper]: {_REPOSITORY}/blob/{ref}/blueprint/sources/paper.pdf" in chapter
    assert "[paper]: ../sources/paper.pdf" not in chapter


@pytest.mark.parametrize(
    "prose", ["[^1]: Grounded in", "[note]: grounded in", "[note]:\tgrounded in", "[note]: grounded\tin"]
)
def test_a_line_that_only_looks_like_a_definition_keeps_its_words_and_has_its_links_rewritten(
    tmp_path: Path, prose: str
) -> None:
    """Python-Markdown reads `[label]: target` as a definition only when at most
    a quoted or parenthesized title follows the target, so a footnote-style line
    with more words is prose. Read as a definition, its first word was taken for
    a destination and the links after it were left pointing at files the site
    does not publish."""
    chapter, ref = _chapter_with(
        tmp_path, f"\n{prose} [Paper](../sources/paper.pdf).\n\n" '[paper]: ../sources/paper.pdf "The paper"\n'
    )

    paper = f"{_REPOSITORY}/blob/{ref}/blueprint/sources/paper.pdf"
    assert f"{prose} [Paper]({paper})." in chapter
    # A definition with a title is still one, and keeps its title.
    assert f'[paper]: {paper} "The paper"' in chapter


def test_definitions_on_consecutive_lines_are_each_rewritten(tmp_path: Path) -> None:
    """Links are rewritten a block at a time, and a definition is a block of
    its own, tab or not, with its title on the next line or not."""
    text = '\nSee [the base] and [the top].\n[the base]:\tbase.md\n[the top]:\ttop.md\n  "The top"\n'
    chapter, _ref = _chapter_with(tmp_path, text, sources=(), repository_url="")

    assert {"[the base]: #base", "[the top]: #top"} <= set(chapter.splitlines())


@pytest.mark.parametrize(
    "rest", ["   ", "\t", '\t"The paper"', ' "The paper"\t', " 'The paper'", " (The paper)", " (The paper)\t"]
)
def test_a_definition_is_rewritten_with_each_title_form_and_tab_markdown_accepts(
    tmp_path: Path, rest: str
) -> None:
    """Python-Markdown expands tabs before it reads a definition, so a tab
    around the title counts as spaces do, and the title may be in double
    quotes, single quotes or parentheses. A definition the rewrite did not
    recognize kept naming a file the site doesn't publish."""
    chapter, ref = _chapter_with(tmp_path, f"\nGrounded in [Paper][paper].\n\n[paper]: ../sources/paper.pdf{rest}\n")

    paper = f"{_REPOSITORY}/blob/{ref}/blueprint/sources/paper.pdf"
    assert f"[paper]: {paper}{rest}".rstrip() in [line.rstrip() for line in chapter.splitlines()]


@pytest.mark.parametrize(
    ("repository_url", "name", "definition"),
    [
        (_REPOSITORY, "paper note.pdf", "[paper]: https://github.com/owner/repo/blob/{ref}/blueprint/sources/paper%20note.pdf"),
        (_REPOSITORY, "paper note.md", "[paper]: ../sources/paper%20note.md"),
        ("", "paper note.md", "[paper]: ../sources/paper%20note.md"),
    ],
)
def test_angle_bracket_reference_destinations_with_spaces_are_rewritten(
    tmp_path: Path, repository_url: str, name: str, definition: str
) -> None:
    """An angle-bracket destination may contain spaces and must stay whole.

    A note is a page of the site, and Python-Markdown reads a definition's
    destination only up to whitespace, in angle brackets or not, so its space
    is encoded. A scan is reached at the verified commit.
    """
    text = f'\nGrounded in [Paper][paper].\n\n[paper]: <../sources/{name}> "Source note"\n'
    chapter, ref = _chapter_with(tmp_path, text, sources=(name,), repository_url=repository_url)

    assert f'{definition.format(ref=ref)} "Source note"' in chapter
    assert f"<../sources/{name}>" not in chapter


def _render_statement_link(
    tmp_path: Path, link: str, *, notes: tuple[str, ...] = (), committed: bool = True
) -> tuple[str, str]:
    """Render a project whose statement body carries *link*, with the extra
    source *notes*, from a commit with repository coordinates if *committed*;
    return the chapter and the commit."""
    project = _with_source_notes(tmp_path)
    for name in ("Smith 2019.pdf", "Smith(2019).pdf"):
        (project / "blueprint/sources" / name).write_bytes(b"%PDF-1.4\n")
    for name in notes:
        (project / "blueprint/sources" / name).write_text("---\n---\n\n# Note\n", encoding="utf-8")
    _edit(project / "blueprint/roadmap/top.md", "The main result.", f"The main result. See {link}.")
    commit = _commit_project(project) if committed else ""
    out = tmp_path / "out"

    render_site(
        project / "blueprint", out, lean_root=project, repository_url=_REPOSITORY if committed else "", ref=commit
    )

    return (out / "wiki/README.md").read_text(encoding="utf-8"), commit


def test_angle_bracket_link_destinations_with_spaces_are_rewritten_whole(tmp_path: Path) -> None:
    """Cut at the space, the link was published as `[Smith](<../sources/Smith)`."""
    chapter, commit = _render_statement_link(tmp_path, "[Smith](<../sources/Smith 2019.pdf>)")

    assert f"[Smith]({_REPOSITORY}/blob/{commit}/blueprint/sources/Smith%202019.pdf)" in chapter


def test_a_site_relative_link_with_an_encoded_space_parenthesis_or_quote_keeps_its_spelling(tmp_path: Path) -> None:
    """Without repository coordinates the note stays on the site where the
    link names it, so the link keeps its percent-encoded spelling. Decoded, its
    space, unbalanced `(` or quote would need angle brackets: the site reads a
    bare quote as opening a title, which the `')` after `[y]` would close."""
    links = (
        "[Smith](../sources/Smith%202019.pdf) and [x](../sources/a%28b.md) and [y](../sources/it%27s.md) "
        "(the 'note')"
    )
    chapter, _ = _render_statement_link(tmp_path, links, committed=False)

    tree = html5lib.parse(site_converter().convert(chapter), treebuilder="etree", namespaceHTMLElements=False)
    card = next(el for el in tree.iter() if el.get("data-autoform-node-id") == "top")
    statement = next(el for el in card.iter() if "bp-thmcontent" in el.get("class", "").split())
    # Exact destinations and the whole visible sentence guard against decoding
    # '(' as a bare-link delimiter and swallowing the following text.
    assert [(el.text, el.get("href")) for el in _authored_body_elements(statement) if el.tag == "a"] == [
        ("Smith", "../sources/Smith%202019.pdf"), ("x", "../sources/a%28b.md"), ("y", "../sources/it%27s.md"),
    ]
    assert " ".join("".join(statement.itertext()).split()) == "The main result. See Smith and x and y (the 'note')."


def test_math_that_reads_like_an_unmoved_link_is_left_alone(tmp_path: Path) -> None:
    """Read as links, `$[X,Y](f(p))$` gained angle brackets and a composite
    argument was dropped as a title, though neither destination moves."""
    math = r"$[X,Y](f(p))$ and $[X,Y](f \circ g)$"
    chapter, _ = _render_statement_link(tmp_path, math)

    assert f"See {math}." in chapter


def test_a_bare_link_with_balanced_parentheses_is_rewritten_whole(tmp_path: Path) -> None:
    """Read only to its first `)`, the target named `Smith(2019`, a file the
    blueprint lacks, so the note got a repository URL that 404s, or, kept on
    the site, a link the strict build rejects."""
    chapter, commit = _render_statement_link(tmp_path, "[Smith](../sources/Smith(2019).pdf)")

    assert f"[Smith]({_REPOSITORY}/blob/{commit}/blueprint/sources/Smith%282019%29.pdf)" in chapter


def test_an_unbalanced_bare_link_leaves_the_rest_of_its_line_alone(tmp_path: Path) -> None:
    """Python-Markdown reads `[x]` as text and `[y]` as a link, so both stay
    that way. Had `a(b.md)` counted as balanced, taking the link's own `)`,
    the title after it would run on to `[y]`'s and drop ` and [y](../sources/c.pdf`."""
    line = "[x](../sources/a(b.md) and [y](../sources/c.pdf)"
    chapter, commit = _render_statement_link(tmp_path, line, notes=("a(b.md", "c.pdf"))

    y = f"{_REPOSITORY}/blob/{commit}/blueprint/sources/c.pdf"
    assert f"The main result. See [x](../sources/a(b.md) and [y]({y})." in chapter


def test_an_escaped_parenthesis_leaves_the_rest_of_its_line_alone(tmp_path: Path) -> None:
    """Python-Markdown reads `\\(` as text, so `[x]` ends at its own `)`.
    Counted as an open parenthesis, `\\(` took that `)`, and the title after it
    ran on to the `)` closing the aside and dropped ` and [y](../sources/c.pdf)`.
    Decoded as the site decodes it, `x` names the captured scan `a(b.pdf`."""
    line = r"(see [x](../sources/a\(b.pdf) and [y](../sources/c.pdf))"
    chapter, commit = _render_statement_link(tmp_path, line, notes=("a(b.pdf", "c.pdf"))

    x, y = (f"{_REPOSITORY}/blob/{commit}/blueprint/sources/{name}" for name in ("a%28b.pdf", "c.pdf"))
    assert f"The main result. See (see [x]({x}) and [y]({y}))." in chapter


def test_a_title_with_parentheses_ends_where_its_link_does(tmp_path: Path) -> None:
    """Ended at the first `)`, `"Smith (2019)"` left `")` on the page. A quoted
    title, in either quote and with or without a space before the `)`, may also
    leave a `(` open, as Python-Markdown reads it; counted as open, it would
    carry the match on to a later `)` and drop the text before it."""
    chapter, commit = _render_statement_link(
        tmp_path,
        '[the paper](../sources/paper.pdf "Smith (2019)")'
        ' (or [its scan](../sources/paper.pdf "Smith (2019" ) for short,'
        " [the scan](../sources/paper.pdf 'Smith (2019') in full)",
        notes=("paper.pdf",),
    )

    paper = f"{_REPOSITORY}/blob/{commit}/blueprint/sources/paper.pdf"
    assert f"See [the paper]({paper}) (or [its scan]({paper}) for short, [the scan]({paper}) in full)." in chapter


def test_a_query_on_a_source_link_is_kept_out_of_the_file_name(tmp_path: Path) -> None:
    """Resolved as part of the path, `?plain=1` reached the repository as
    `.draft.md%3Fplain%3D1`. A link to a note on the site keeps it as typed."""
    chapter, commit = _render_statement_link(
        tmp_path,
        "[the draft](../sources/.draft.md?plain=1#L3) and [the note](../sources/paper.md?plain=1#L3)",
        notes=(".draft.md",),
    )

    assert f"[the draft]({_REPOSITORY}/blob/{commit}/blueprint/sources/.draft.md?plain=1#L3)" in chapter
    assert "[the note](../sources/paper.md?plain=1#L3)" in chapter


@pytest.mark.parametrize(
    ("page", "body", "kept", "warning"),
    [
        (
            "roadmap/top.md",
            "See [lemma 3](../sources/lemma-3.md).",
            "See lemma 3.",
            "top: links to '../sources/lemma-3.md', which the verified commit does not hold, so the site does not "
            "link it",
        ),
        (
            "sources/paper.md",
            "See [p. 12](scan.pdf#page=12).",
            "See p. 12.",
            "sources/paper.md: links to 'scan.pdf#page=12', which the verified commit does not hold, so the site "
            "does not link it",
        ),
        (
            "sources/paper.md",
            "See ![the plate](plate.png).",
            "See the plate.",
            "sources/paper.md: shows 'plate.png', which the verified commit does not hold, so it keeps only the "
            "image's text",
        ),
        (
            "sources/paper.md",
            "See ![the plate][p].\n\n[p]: plate.png",
            "See the plate.",
            "sources/paper.md: shows 'plate.png', which the verified commit does not hold, so it keeps only the "
            "image's text",
        ),
        (
            "sources/paper.md",
            "See [p. 12][s].\n\n[s]: scan.pdf#page=12",
            "See p. 12.",
            "sources/paper.md: links to 'scan.pdf#page=12', which the verified commit does not hold, so the site "
            "does not link it",
        ),
    ],
    ids=[
        "a-missing-note-from-a-chapter", "a-scan-kept-out-of-git", "an-image", "a-reference-image", "a-reference-link",
    ],
)
def test_a_link_to_a_file_the_verified_commit_lacks_under_sources_keeps_its_text(
    tmp_path: Path, page: str, body: str, kept: str, warning: str
) -> None:
    """Every path under `sources/` went to the repository, so a missing note got
    a link that 404s; kept on the site, it failed the strict build the Pages
    workflow runs, which every note's links meet once notes are pages, though
    a scan kept out of git builds locally. So the link keeps its text, with a
    warning naming the file, and an image, inline or by reference, its own."""
    project = _with_source_notes(tmp_path)
    blueprint = project / "blueprint"
    if page == "roadmap/top.md":
        _edit(blueprint / page, "The main result.", f"The main result. {body}")
    else:
        _edit(blueprint / page, "Transcribed statements from the paper.", body)
    ref = _commit_project(project)

    report = render_site(blueprint, tmp_path / "out", lean_root=project, repository_url=_REPOSITORY, ref=ref)

    published = "wiki/README.md" if page == "roadmap/top.md" else page
    assert kept in (tmp_path / "out" / published).read_text(encoding="utf-8")
    assert warning in report.warnings


def test_a_file_the_commit_holds_but_the_checkout_lacks_is_linked_at_the_commit(tmp_path: Path) -> None:
    """What the commit holds is read from the commit, so a scan or a note
    deleted from the checkout after it was committed, or left out of a sparse
    one, is linked at the commit, as a full checkout links it, not reported
    missing; the site has no page for the note."""
    project = _with_source_notes(tmp_path)
    sources = project / "blueprint/sources"
    (sources / "scan.pdf").write_bytes(b"%PDF-1.4\n")
    (sources / "other.md").write_text("---\n---\n\n# Other\n", encoding="utf-8")
    _edit(
        sources / "paper.md",
        "Transcribed statements from the paper.",
        "See [p. 12](scan.pdf#page=12) and [the other note](other.md).",
    )
    ref = _commit_project(project)
    (sources / "scan.pdf").unlink()
    (sources / "other.md").unlink()

    report = render_site(project / "blueprint", tmp_path / "out", lean_root=project, repository_url=_REPOSITORY, ref=ref)

    note = (tmp_path / "out/sources/paper.md").read_text(encoding="utf-8")
    repository = f"{_REPOSITORY}/blob/{ref}/blueprint/sources"
    assert f"See [p. 12]({repository}/scan.pdf#page=12) and [the other note]({repository}/other.md)." in note
    assert not [warning for warning in report.warnings if "does not hold" in warning]


def test_a_hidden_source_note_the_commit_lacks_keeps_its_text(tmp_path: Path) -> None:
    """Capture skips hidden files, so render verifies a commit that lacks an
    uncommitted hidden note, whose repository link would 404. What the commit
    holds is read from the commit, so the link keeps its text, with a warning,
    as one to any file the commit lacks does."""
    project = _with_source_notes(tmp_path)
    top = project / "blueprint/roadmap/top.md"
    _edit(top, "The main result.", "The main result. See [the draft](../sources/.draft.md).")
    ref = _commit_project(project)
    (project / "blueprint/sources/.draft.md").write_text("---\n---\n\n# Draft\n", encoding="utf-8")

    report = render_site(project / "blueprint", tmp_path / "out", lean_root=project, repository_url=_REPOSITORY, ref=ref)

    assert "See the draft." in (tmp_path / "out/wiki/README.md").read_text(encoding="utf-8")
    assert (
        "top: links to '../sources/.draft.md', which the verified commit does not hold, so the site does not link it"
        in report.warnings
    )


def test_without_the_commits_file_list_a_hidden_source_note_keeps_its_repository_link(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """When Git does not list the commit, the copy says what it holds, and the
    copy has no hidden path, so a hidden note keeps its repository link."""
    monkeypatch.setattr(render_module, "tracked_files", lambda *_args: None)

    chapter, commit = _render_statement_link(tmp_path, "[the draft](../sources/.draft.md)", notes=(".draft.md",))

    assert f"[the draft]({_REPOSITORY}/blob/{commit}/blueprint/sources/.draft.md)" in chapter


@pytest.mark.parametrize(
    ("definition", "published"),
    [
        ("> [s]: scan.pdf", "> [s]: {scan}"),
        ("- [s]: scan.pdf", "- [s]: {scan}"),
        ("1. [s]: scan.pdf", "1. [s]: {scan}"),
        ("> - [s]: scan.pdf", "> - [s]: {scan}"),
        ("- > [s]: scan.pdf", "- > [s]: {scan}"),
        ("1. - [s]: scan.pdf", "1. - [s]: {scan}"),
        (">\t[s]: scan.pdf", ">   [s]: {scan}"),
        ("- [s]: scan.pdf\n  carried on", "- [s]: {scan}\n  carried on"),
        ("- [w]: https://example.com\n  Our [copy of\n  the scan](scan.pdf).", "Our [copy of\n  the scan]({scan})."),
        (
            "- [w]: https://example.com\n  [v]: https://example.org\n  Our [copy of\n  the scan](scan.pdf).",
            "Our [copy of\n  the scan]({scan}).",
        ),
        ("- [s]: missing.pdf\n- after", "* \n- after"),
        ("- The book.\n- [s]: missing.pdf", "- The book.\n* "),
        ("Text.\n- [s]: scan.pdf", "Text.\n- [s]: scan.pdf"),
    ],
    ids=[
        "quote",
        "bullet",
        "ordered",
        "quoted-bullet",
        "quote-in-an-item",
        "nested-item",
        "tab-after-a-quote-marker",
        "carried-on",
        "wrapped-link-carried-on",
        "wrapped-link-after-two-definitions",
        "dropped",
        "dropped-from-a-later-item",
        "carrying-on-a-paragraph",
    ],
)
def test_a_definition_in_a_quote_or_a_list_item_moves_as_any_other(
    tmp_path: Path, definition: str, published: str
) -> None:
    """The site reads a definition in a quote or a list item too, after any
    order of markers and once tabs are expanded, so one there naming a scan
    under sources/ points at the repository at a verified commit, where it
    named a file the site lacks and failed the strict build. The lines an item
    carries on with are one paragraph, so a link wrapped there moves too. One
    it drops leaves its item empty, as on the site, with `*` for `-`, which on
    a later line would underline the item before as a heading. A marker that
    carries on a paragraph opens nothing, so that line stays text."""
    project = _with_source_notes(tmp_path)
    sources = project / "blueprint/sources"
    (sources / "scan.pdf").write_bytes(b"%PDF-1.4\n")
    _edit(sources / "paper.md", "Transcribed statements from the paper.", f"See [the scan][s].\n\n{definition}")
    ref = _commit_project(project)

    render_site(project / "blueprint", tmp_path / "out", lean_root=project, repository_url=_REPOSITORY, ref=ref)

    note = (tmp_path / "out/sources/paper.md").read_text(encoding="utf-8")
    assert published.format(scan=f"{_REPOSITORY}/blob/{ref}/blueprint/sources/scan.pdf") in note


def test_a_wrapped_link_after_a_list_items_definition_still_moves(tmp_path: Path) -> None:
    """A list item that opens with a definition goes on in a paragraph the site
    reads as one, so a link whose text wraps there still moves; read a line at
    a time, it kept naming a node file its chapter absorbs."""
    project = _project(tmp_path)
    _edit(
        project / "blueprint/roadmap/top.md",
        "The main result.",
        "The main result.\n\n- [w]: https://example.com/book\n  It uses [the base\n  object](base.md).",
    )

    render_site(project / "blueprint", tmp_path / "out", lean_root=project)

    assert "It uses [the base\n  object](#base)." in (tmp_path / "out/wiki/README.md").read_text(encoding="utf-8")


def test_a_hidden_source_note_keeps_its_repository_link(tmp_path: Path) -> None:
    """The capture skips hidden files, so the existence check kept a committed
    hidden note's link on the site, which does not publish the note, and the
    strict build failed on a link that resolved in the repository."""
    chapter, commit = _render_statement_link(tmp_path, "[the draft](../sources/.draft.md)", notes=(".draft.md",))

    assert f"[the draft]({_REPOSITORY}/blob/{commit}/blueprint/sources/.draft.md)" in chapter


def test_a_link_to_the_sources_directory_names_its_repository_tree(tmp_path: Path) -> None:
    """The existence check lets the directory through. A check for a file would
    publish `../sources`, which the site lacks and a strict build only logs."""
    chapter, commit = _render_statement_link(tmp_path, "[the notes](../sources/)")

    assert f"[the notes]({_REPOSITORY}/tree/{commit}/blueprint/sources)" in chapter


def test_a_query_on_a_node_link_is_kept_before_its_anchor(tmp_path: Path) -> None:
    """Resolved as part of the path, the query hid the node, and the link kept
    naming a file its chapter absorbs. A page that stays on the site keeps its
    query too."""
    project = _project(tmp_path)
    _edit(
        project / "blueprint/coverage/README.md",
        "Source audit pending",
        "See [Top](../roadmap/top.md?plain=1) and [the overview](../README.md?plain=1).",
    )

    render_site(project / "blueprint", tmp_path / "out", lean_root=project)

    published = (tmp_path / "out/coverage/README.md").read_text(encoding="utf-8")
    assert "See [Top](../wiki/README.md?plain=1#top) and [the overview](../README.md?plain=1)." in published


def test_a_link_whose_text_wraps_points_at_its_card(tmp_path: Path) -> None:
    """Read a line at a time, the link was published as written, to a file its chapter absorbs."""
    project = _project(tmp_path)
    _edit(project / "blueprint/roadmap/README.md", "develops the base object", "develops [the base\nobject](base.md)")

    render_site(project / "blueprint", tmp_path / "out", lean_root=project)

    chapter = (tmp_path / "out/wiki/README.md").read_text(encoding="utf-8")
    assert "develops [the base\nobject](#base) before" in chapter


def test_a_link_whose_text_wraps_in_code_is_published_as_typed(tmp_path: Path) -> None:
    project = _project(tmp_path)
    code = (
        "As `[the base\nobject](base.md)` shows:\n\n    [the base\n    object](base.md)\n\n"
        "```\n[the base\nobject](base.md)\n```\n"
    )
    _edit(project / "blueprint/roadmap/README.md", "## Definitions", f"{code}\n## Definitions")

    render_site(project / "blueprint", tmp_path / "out", lean_root=project)

    assert code in (tmp_path / "out/wiki/README.md").read_text(encoding="utf-8")


@pytest.mark.parametrize(
    ("text", "expected"),
    [
        # A destination on the next line moves where it stands, after a quote's marker, which is no target, and an
        # image the site leaves out keeps its text, as on one line.
        ("> See [the paper](\n> https://example.org/paper).\n", "> See [the paper](\n> https://example.org/paper).\n"),
        ("> See [X](\n> x.md).\n", "> See [X](\n> #x).\n"),
        ("See ![the figure](\n../drafts/f.png) now.\nNext.\n", "See the figure now.\nNext.\n"),
        # A title on the next line goes, but not its line, so every later line keeps its number.
        ('See [X](x.md\n  "The X") here.\nNext.\n', "See [X](#x\n) here.\nNext.\n"),
        ("[two\nlines]: ../drafts/idea.md\nNext.\n", "\n\nNext.\n"),
        # In a paragraph a list marker is text, and a label the line above takes for its target defines nothing.
        (
            "See [a][n].\n\nText\n- [n]:\n  ../drafts/idea.md\n\nNext.\n",
            "See [a][n].\n\nText\n- [n]:\n  ../drafts/idea.md\n\nNext.\n",
        ),
        (
            "See [N][n] and [A][a].\n\n[a]:\n[n]:\n  ../drafts/idea.md\n",
            "See [N][n] and [A][a].\n\n[a]:\ntheorems/%5Bn%5D%3A\n  ../drafts/idea.md\n",
        ),
        # The site reads no definition whose label holds a bracket.
        ("[a [b\nc]: ../drafts/idea.md\n\nNext.\n", "[a [b\nc]: ../drafts/idea.md\n\nNext.\n"),
        # A backtick in a comment, which the page never reads, pairs with none on the next line.
        ("See <!-- a ` tick --> [X](x.md) and\nmore ` text.\n", "See <!-- a ` tick --> [X](#x) and\nmore ` text.\n"),
        # A definition that goes takes its title, and a reference link that used it keeps only its text: wrapped,
        # with its second label below it, inside an inline link's text, or where its text would start a heading.
        ('[i]: ../drafts/idea.md\n  "Idea"\nNext.\n', "\n\nNext.\n"),
        ("> See [the\n> notes][n] now.\n>\n> [n]: ../drafts/idea.md\n", "> See the\n> notes now.\n>\n> \n"),
        ("> See [the notes]\n> [n] now.\n\n[n]: ../drafts/idea.md\n", "> See the notes now.\n\n\n"),
        (
            "Fixed in\n[#724][n] last week, and [a reference in [a link][n]](x.md).\n\n[n]: ../drafts/idea.md\n",
            "Fixed in\n\\#724 last week, and [a reference in a link](#x).\n\n\n",
        ),
    ],
    ids=[
        "quoted-url", "quoted-article", "image-below", "title-below", "two-line-label", "listed-label-in-a-paragraph",
        "label-taken-for-a-target", "bracket-label", "comment-tick",
        "definition-title-goes", "quoted-wrapped-reference", "second-label-below", "reference-in-a-link",
    ],
)
def test_a_block_is_rewritten_in_its_own_lines(tmp_path: Path, text: str, expected: str) -> None:
    """A body hoisted onto its chapter's page, one folder up, has its links rewritten a block at a time."""
    from autoform_cli.ui.page_links import _rewrite_links

    blueprint = tmp_path / "blueprint"
    source_dir = blueprint / "roadmap" / "ch" / "theorems"
    page = tmp_path / "out" / "wiki" / "ch" / "README.md"

    rewritten = _rewrite_links(
        text,
        source_dir=source_dir,
        page=page,
        blueprint=blueprint,
        destination=tmp_path / "out",
        node_sources={(source_dir / "x.md").resolve(): "ch/theorems/x"},
        targets={"ch/theorems/x": (page, "x")},
        unpublished=(blueprint / "roadmap" / "ch" / "drafts",),
    )

    assert rewritten == expected


def test_a_query_on_a_book_link_keeps_its_chapter_in_the_book(tmp_path: Path) -> None:
    """Read as part of the path, the query hid the chapter from the book's page order."""
    project = _project(tmp_path)
    _edit(project / "blueprint/README.md", "(roadmap/README.md)", "(roadmap/README.md?plain=1)")

    render_site(project / "blueprint", tmp_path / "out", lean_root=project)

    assert "[Roadmap](wiki/README.md)" in (tmp_path / "out/SUMMARY.md").read_text(encoding="utf-8")


def test_a_fresh_vault_reports_no_work_rather_than_one_ready_item(tmp_path: Path) -> None:
    """The roadmap landing page is not a formalization target.

    Counting every childless article made a freshly scaffolded vault claim
    "0 of 1 targets complete, 1 ready now", so the site described work before any
    had been planned.
    """
    from autoform_cli.scaffold import scaffold_project

    project = tmp_path / "project"
    scaffold_project(project, title="Empty")
    out = tmp_path / "out"

    render_site(project / "blueprint", out)

    overview = (out / "README.md").read_text(encoding="utf-8")
    assert '<p class="bp-hero-status">No statements yet.</p>' in overview
    assert "items settled" not in overview
    assert "bp-hero-figures" not in overview and "bp-hero-bar" not in overview
    # The shared shell exists even before any mathematical work is planned.
    # Its empty graph and result index must not invent ready work.
    assert overview.count('class="bp-dag-viewer"') == overview.count('class="bp-reading-source"') == 1
    assert 'data-page-href="index.html"' in overview
    payload = json.loads((out / "dependencies.json").read_text(encoding="utf-8"))
    assert payload["schema"] == "autoform-dag-view/v2"
    assert payload["nodes"] == payload["edges"] == []
    index = json.loads((out / "dependencies/index.json").read_text(encoding="utf-8"))
    assert index["schema"] == "autoform-dag-search/v1"
    assert index["relations"] == []
    assert not any(record["result"] for record in index["nodes"])
    assert "bp-next-target" not in overview
    # No compact chapter counts are needed until there are mathematical scopes to browse.
    assert "bp-hero-counts" not in overview


def test_a_directory_link_uses_tree_even_when_the_repo_url_says_blob() -> None:
    """Deriving the directory URL by replacing the first `/blob/` rewrote the
    repository's own path when that happened to contain one."""
    from autoform_cli.ui.render import _SourceBase

    base = _SourceBase("https://git.example/blob/x/repo", "abc", "blueprint/sources")

    assert base.href(("paper.md",)) == (
        "https://git.example/blob/x/repo/blob/abc/blueprint/sources/paper.md"
    )
    assert base.href(()) == "https://git.example/blob/x/repo/tree/abc/blueprint/sources"


def test_render_leaves_html_comments_out_of_the_site_but_not_out_of_code(tmp_path: Path) -> None:
    """A comment is a note to the authors, but one in a code block is code:
    the site shows it as typed, as GitHub does, so a statement's box shows
    every character of the statement an approval binds."""

    project = _project(tmp_path)
    top = project / "blueprint" / "roadmap" / "top.md"
    top.write_text(
        top.read_text(encoding="utf-8").replace(
            "The main result.",
            "The main result.<!-- secret note --> Shown.<!-->gone--> Mark one with `<!-- ... -->`.\n\n"
            "```text\nfenced <!-- kept in a fence -->\n```\n\n    indented <!-- kept indented -->",
        ),
        encoding="utf-8",
    )

    render_site(project / "blueprint", tmp_path / "out", lean_root=project)
    page = (tmp_path / "out/wiki/README.md").read_text(encoding="utf-8")
    assert "The main result. Shown." in page
    assert "secret note" not in page and "gone" not in page
    box = site_converter().convert(get_data(page)[0])
    assert "<code>fenced &lt;!-- kept in a fence --&gt;\n</code>" in box
    assert "<code>indented &lt;!-- kept indented --&gt;\n</code>" in box
    assert "Mark one with <code>&lt;!-- ... --&gt;</code>." in box


def _count_relative_links(monkeypatch: pytest.MonkeyPatch) -> list[Path]:
    """Record the target of every `relative_link` call render makes."""
    calls: list[Path] = []
    relative_link = page_links_module.relative_link

    def counting(target: Path, output: Path, link_extension: str) -> str:
        calls.append(target)
        return relative_link(target, output, link_extension)

    monkeypatch.setattr(page_links_module, "relative_link", counting)
    return calls


def test_node_links_resolve_each_target_page_once(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """Building a link per node resolved paths on disk once per node on every
    page, which made render time grow with the square of the node count."""
    from autoform_cli.ui.render import _anchored_links

    chapter, other, page = tmp_path / "a.md", tmp_path / "b" / "README.md", tmp_path / "page.md"
    targets = {f"a/{index}": (chapter, f"n{index}") for index in range(20)}
    targets["b"] = (other, "")
    targets["here"] = (page, "self")
    calls = _count_relative_links(monkeypatch)
    resolved: list[Path] = []
    resolve = Path.resolve

    def counting_resolve(self: Path, strict: bool = False) -> Path:
        resolved.append(self)
        return resolve(self, strict)

    monkeypatch.setattr(Path, "resolve", counting_resolve)

    links = _anchored_links(targets, page)

    # A page reads only the nodes it shows, so nothing is linked before then,
    # and reading one node links only its own target page.
    assert calls == resolved == []
    assert links["a/7"] == "a.html#n7"
    assert calls == [chapter]
    assert links["b"] == "b/index.html"
    assert links["here"] == "#self"
    assert dict(links) == {
        **{f"a/{index}": f"a.html#n{index}" for index in range(20)},
        "b": "b/index.html",
        "here": "#self",
    }
    assert sorted(calls) == [chapter, other]
    # Once to compare it with the current page, once inside relative_link.
    assert resolved.count(chapter) <= 2
    # An explorer page copies only the links it draws.
    assert render_module._node_links(targets, page, ("a/2", "a/2", "b")) == {"a/2": "a.html#n2", "b": "b/index.html"}


def test_a_render_resolves_each_path_once_and_forgets_it_afterwards(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """Pages and nodes are resolved many times in one render, so resolving_once
    remembers each spelling until the block ends; a nested block shares it."""
    from autoform_cli._fs import resolve, resolving_once

    page = tmp_path / "page.md"
    resolved: list[Path] = []
    original = Path.resolve

    def counting_resolve(self: Path, strict: bool = False) -> Path:
        resolved.append(self)
        return original(self, strict)

    monkeypatch.setattr(Path, "resolve", counting_resolve)

    with resolving_once():
        assert resolve(page) == resolve(page) == original(page)
        with resolving_once():
            assert resolve(page) == original(page)
        assert resolved == [page]
    assert resolve(page) == original(page)
    assert resolved == [page, page]


def test_a_later_render_sees_a_link_retargeted_after_an_earlier_one(tmp_path: Path) -> None:
    from autoform_cli._fs import resolve, resolving_once

    (tmp_path / "a").mkdir()
    (tmp_path / "b").mkdir()
    link = tmp_path / "link"
    try:
        link.symlink_to(tmp_path / "a", target_is_directory=True)
    except OSError:
        pytest.skip("symlinks are unavailable")

    with resolving_once():
        assert resolve(link / "page.md") == (tmp_path / "a").resolve() / "page.md"
    link.unlink()
    link.symlink_to(tmp_path / "b", target_is_directory=True)
    with resolving_once():
        assert resolve(link / "page.md") == (tmp_path / "b").resolve() / "page.md"


def test_the_same_link_from_two_folders_reaches_each_folders_file(tmp_path: Path) -> None:
    """Render resolves each linked path once for the whole site, so a link two
    leaves write alike must still lead from each to its own folder's file."""

    project = _project(tmp_path)
    roadmap = project / "blueprint" / "roadmap"
    _edit(roadmap / "README.md", "- [Top](top.md)\n", "- [Top](top.md)\n- [Chapter](ch/README.md)\n")
    chapter = roadmap / "ch"
    chapter.mkdir()
    (chapter / "README.md").write_text("# Chapter\n\n- [One](one/leaf.md)\n- [Two](two/leaf.md)\n", encoding="utf-8")
    for folder in ("one", "two"):
        (chapter / folder / "figures").mkdir(parents=True)
        (chapter / folder / "figures" / "plot.md").write_text(f"# Plot {folder}\n\nA plot.\n", encoding="utf-8")
        write_annotated(
            chapter / folder / "leaf.md",
            f"---\ndeclaration: theorem\n---\n\n# Leaf {folder}\n\nSee [the plot](figures/plot.md).\n",
        )

    render_site(project / "blueprint", tmp_path / "out", lean_root=project)

    page = (tmp_path / "out/wiki/ch/README.md").read_text(encoding="utf-8")
    assert "[the plot](one/figures/plot.md)" in page
    assert "[the plot](two/figures/plot.md)" in page


def test_rewriting_a_page_links_only_the_nodes_it_names(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    """A page uses the few node links it contains, so rewriting it should not
    build a link for every node in the graph."""
    from autoform_cli.ui.page_links import _rewrite_links

    blueprint, destination = tmp_path / "blueprint", tmp_path / "out"
    source_dir = blueprint / "roadmap"
    source_dir.mkdir(parents=True)
    chapter, other, page = destination / "a.md", destination / "b.md", destination / "page.md"
    targets = {"a/x": (chapter, "x"), "a/z": (chapter, "z"), "b/y": (other, "y")}
    node_sources = {
        (source_dir / "x.md").resolve(): "a/x",
        (source_dir / "z.md").resolve(): "a/z",
        (source_dir / "y.md").resolve(): "b/y",
    }
    calls = _count_relative_links(monkeypatch)

    def rewrite(text: str) -> str:
        return _rewrite_links(
            text,
            source_dir=source_dir,
            page=page,
            blueprint=blueprint,
            destination=destination,
            node_sources=node_sources,
            targets=targets,
        )

    assert rewrite("Plain prose.\n") == "Plain prose.\n"
    assert calls == []
    assert rewrite("See [X](x.md).\n") == "See [X](a.md#x).\n"
    assert calls == [chapter]
    calls.clear()
    assert (
        rewrite("See [X on `[0,1]^n`](x.md).\n")
        == "See [X on `[0,1]^n`](a.md#x).\n"
    )
    assert calls == [chapter]
    calls.clear()
    # Two nodes on the same chapter page cost one link to it, not one each.
    assert rewrite("[X](x.md), [Z](z.md)\n") == "[X](a.md#x), [Z](a.md#z)\n"
    assert calls == [chapter]


def test_an_escaped_link_destination_is_resolved_as_the_site_reads_it(tmp_path: Path) -> None:
    """Read with its backslash, `[Base](base\\_lemma.md)` named no article, and
    its chapter page linked a file the site does not publish. The site keeps
    the backslashes in math and in a reference definition, and so does render."""
    from autoform_cli.ui.page_links import _rewrite_links

    blueprint, destination = tmp_path / "blueprint", tmp_path / "out"
    source_dir = blueprint / "roadmap"
    chapter = destination / "wiki/README.md"

    def rewrite(text: str) -> str:
        return _rewrite_links(
            text,
            source_dir=source_dir,
            page=chapter,
            blueprint=blueprint,
            destination=destination,
            node_sources={(source_dir / "base_lemma.md").resolve(): "base_lemma"},
            targets={"base_lemma": (chapter, "base_lemma")},
            left_out=frozenset({(source_dir / "fig_a.svg").resolve()}),
        )

    assert rewrite(r"[Base](base\_lemma.md), [it](<base\_lemma.md>)") == "[Base](#base_lemma), [it](#base_lemma)"
    assert rewrite(r"Drawn in ![the figure](fig\_a.svg).") == "Drawn in the figure."
    # A link that does not move stays as written.
    assert rewrite(r"See [the chapter](../other\_ch/README.md).") == r"See [the chapter](../other\_ch/README.md)."
    assert rewrite("[b]: base\\_lemma.md\n") == "[b]: base\\_lemma.md\n"
    # A code span over a line break is one span, as on the site, so the link after it is read too;
    # masked a line at a time, its closing backtick and the next one held the destination.
    assert rewrite("See `a\nb` and [Base](base\\_lemma.md) or `c`.\n") == "See `a\nb` and [Base](#base_lemma) or `c`.\n"
    # Only an angle-bracketed destination can hold math: a bare one ends at its mask's blanks.
    # Python-Markdown escapes no %.
    line = r"[math](<\(b\_c\)\_d\%.md>)"
    match = page_links_module._MARKDOWN_LINK.search(page_links_module._link_mask(line))
    assert page_links_module._inline_destination(line, match) == r"<\(b\_c\)_d\%.md>"


def test_a_display_formula_is_published_as_written(tmp_path: Path) -> None:
    """The site reads a block from `$$`, `\\[` or `\\begin` to its closing delimiter as one
    formula, whose brackets are TeX. Render moved a leaf's `(n)` there as a link's destination,
    and cut `[a](../hidden/n)` down to its text."""
    from autoform_cli.ui.page_links import _rewrite_links

    blueprint, destination = tmp_path / "blueprint", tmp_path / "out"
    dropped: list[str] = []

    def rewrite(text: str) -> str:
        return _rewrite_links(
            text,
            source_dir=blueprint / "roadmap/definitions",
            page=destination / "wiki/README.md",
            blueprint=blueprint,
            destination=destination,
            node_sources={},
            targets={},
            unpublished=((blueprint / "roadmap/hidden").resolve(),),
            dropped=dropped,
        )

    for formula in (
        "$$\nS_f[\\alpha, \\beta](n) = 1\n$$\n",
        "\\[\nS[a](../hidden/n)\n\\]\n",
        "\\begin{align}\nS[a](n) &= 1\n\\end{align}\n",
    ):
        assert rewrite(formula) == formula
    assert dropped == []
    # A formula that carries on a paragraph is text on the site, so its link moves.
    assert rewrite("Text\n$$\n[a](b.md)\n$$\n") == "Text\n$$\n[a](definitions/b.md)\n$$\n"


def test_the_hierarchical_explorer_indexes_nodes_without_a_full_graph(tmp_path: Path) -> None:
    """Global search jumps into a small scope instead of fitting every node."""
    from autoform_cli.ui.graph_pages import scope_page_path, write_graph_pages

    project = _project(tmp_path)
    graph = load_graph(project / "blueprint")
    destination = tmp_path / "out"
    requested: list[tuple[Path, tuple[str, ...]]] = []

    def node_links(page: Path, node_ids) -> dict[str, str]:
        selected = tuple(node_ids)
        requested.append((page, selected))
        return {node_id: f"roadmap.html#{node_id}" for node_id in selected}

    written = write_graph_pages(graph, derive(graph), destination, node_links=node_links)

    # Each explorer page asks once, and only for the articles its payload draws.
    assert sorted(page for page, _ids in requested) == sorted(written)
    for page, ids in requested:
        payload = json.loads(page.with_suffix(".json").read_text(encoding="utf-8"))
        assert set(ids) == {node["id"] for node in payload["nodes"] if node["kind"] == "node"}
    pages = {
        node_id: scope_page_path(destination, node_id, parent=graph.nodes[node_id].parent)
        for node_id in ("base", "top")
    }
    assert len(set(pages.values())) == 1
    assert pages["base"] == destination / "dependencies/chapters/roadmap.md"
    assert not (destination / "dependencies/nodes").exists()
    index = json.loads((destination / "dependencies/index.json").read_text(encoding="utf-8"))
    assert index["schema"] == "autoform-dag-search/v1"
    assert {node["id"] for node in index["nodes"]} == {"roadmap", "base", "top"}
    assert {node["url"] for node in index["nodes"] if node["id"] in pages} == {
        "chapters/roadmap.html#node=base",
        "chapters/roadmap.html#node=top",
    }


def _book_order_project(tmp_path: Path) -> Path:
    """A zeta(7)-shaped book: chapters zeta, alpha, then the irrationality
    proof, which comes first by path but the roadmap lists last. Each chapter
    lists its second result before its first."""
    project = _project(tmp_path)
    roadmap = project / "blueprint/roadmap"
    (roadmap / "README.md").write_text(
        "---\n---\n\n# Roadmap\n\n## Chapters\n\n"
        "- [Zeta](zeta/README.md)\n- [Alpha](alpha/README.md)\n- [Irrationality proof](irrationality-proof/README.md)\n",
        encoding="utf-8",
    )
    for name in ("base.md", "top.md"):
        (roadmap / name).unlink()
    for chapter, title, depends in (
        ("zeta", "Zeta", ""),
        ("alpha", "Alpha", ""),
        ("irrationality-proof", "Irrationality proof", "- [Zeta](../zeta/first.md)\n- [Alpha](../alpha/first.md)\n"),
    ):
        (roadmap / chapter).mkdir()
        (roadmap / chapter / "README.md").write_text(
            f"---\n---\n\n# {title}\n\n## Results\n\n- [Second](second.md)\n- [First](first.md)\n",
            encoding="utf-8",
        )
        write_annotated(
            roadmap / chapter / "first.md",
            f"---\ndeclaration: theorem\n---\n\n# {title} first\n\nA result.\n\n## Depends on\n\n"
            f"{depends or 'This node has no prerequisites.'}\n",
        )
        write_annotated(
            roadmap / chapter / "second.md",
            f"---\ndeclaration: theorem\n---\n\n# {title} second\n\nAnother result.\n",
        )
    return project


def test_the_search_index_follows_the_book_order(tmp_path: Path) -> None:
    project = _book_order_project(tmp_path)
    out = tmp_path / "out"

    render_site(project / "blueprint", out, lean_root=project)

    index = json.loads((out / "dependencies/index.json").read_text(encoding="utf-8"))
    ids = [node["id"] for node in index["nodes"]]
    scopes = list(dict.fromkeys(node["scope"] for node in index["nodes"] if node["scope"] != "roadmap"))
    assert scopes == ["zeta", "alpha", "irrationality-proof"]
    assert ids.index("zeta/second") < ids.index("zeta/first")
    # Reordering the nodes keeps every relation on the same two articles.
    graph = load_graph(project / "blueprint")
    assert {tuple(row[:2]) for row in _decoded_relations(index)} == {
        (source, node.id) for node in graph.nodes.values() for source in node.dependencies
    }
    summary = (out / "SUMMARY.md").read_text(encoding="utf-8")
    chapters = re.findall(r"\(wiki/([^)]+)/README\.md\)", summary)
    assert chapters == [node_id for node_id in ids if node_id in chapters]
    assert chapters[-1] == "irrationality-proof"


def test_render_reads_each_page_of_the_book_once_for_its_order(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    project = _book_order_project(tmp_path)
    read: list[Path] = []
    book_links = book_order_module._book_links

    def counted(source: Path, blueprint: Path, targets: object) -> list[Path]:
        read.append(source)
        return book_links(source, blueprint, targets)

    monkeypatch.setattr(book_order_module, "_book_links", counted)
    render_site(project / "blueprint", tmp_path / "out", lean_root=project)

    # The search index and SUMMARY.md share one walk.
    assert read and len(read) == len(set(read))


def _summary_chapters(out: Path) -> list[str]:
    return re.findall(r"\(wiki/([^)]+)/README\.md\)", (out / "SUMMARY.md").read_text(encoding="utf-8"))


def test_a_commented_out_link_leaves_the_book_order_alone(tmp_path: Path) -> None:
    """Issue #535: the book read links inside HTML comments, so a commented-out
    link, on its own lines or beside another link, moved its chapter forward."""
    project = _book_order_project(tmp_path)
    roadmap = project / "blueprint/roadmap/README.md"
    proof = "[Irrationality proof](irrationality-proof/README.md)"
    roadmap.write_text(
        roadmap.read_text(encoding="utf-8")
        .replace("## Chapters\n\n", f"## Chapters\n\n<!--\n- {proof}\n-->\n\n")
        .replace("- [Zeta](zeta/README.md)\n", f"- [Zeta](zeta/README.md) <!-- {proof} -->\n"),
        encoding="utf-8",
    )
    out = tmp_path / "out"

    render_site(project / "blueprint", out, lean_root=project)

    assert _summary_chapters(out) == ["zeta", "alpha", "irrationality-proof"]


def test_a_comment_opener_in_code_hides_no_link_from_the_book_order(tmp_path: Path) -> None:
    """Review of #540: reading the page's comments as the graph does, a `<!--`
    in a code span hid every link up to a later comment, and the book fell back
    to path order."""
    project = _book_order_project(tmp_path)
    roadmap = project / "blueprint/roadmap/README.md"
    authored = roadmap.read_text(encoding="utf-8")
    aside = "## Chapters\n\nHide a line with `<!--` before it.\n\n"
    roadmap.write_text(authored.replace("## Chapters\n\n", aside) + "\n<!-- TODO -->\n", encoding="utf-8")
    out = tmp_path / "out"

    render_site(project / "blueprint", out, lean_root=project)

    assert _summary_chapters(out) == ["zeta", "alpha", "irrationality-proof"]


def test_a_chapter_link_whose_text_wraps_places_its_chapter(tmp_path: Path) -> None:
    """Read a line at a time, the link placed nothing, and zeta fell to the end of the book."""
    project = _book_order_project(tmp_path)
    _edit(
        project / "blueprint/roadmap/README.md", "- [Zeta](zeta/README.md)", "- [The zeta\n  chapter](zeta/README.md)"
    )
    out = tmp_path / "out"

    render_site(project / "blueprint", out, lean_root=project)

    assert _summary_chapters(out) == ["zeta", "alpha", "irrationality-proof"]


@pytest.mark.parametrize(
    ("contents", "section", "chapters"),
    (
        # The roadmap lists alpha's section but never alpha itself.
        (
            "- [Zeta](zeta/README.md)\n- [Beta](alpha/beta/README.md)\n"
            "- [Irrationality proof](irrationality-proof/README.md)\n",
            "alpha/beta",
            ["zeta", "alpha", "alpha/beta", "irrationality-proof"],
        ),
        # The roadmap lists one of alpha's results but never alpha itself.
        (
            "- [Zeta](zeta/README.md)\n- [Alpha second](alpha/second.md)\n"
            "- [Irrationality proof](irrationality-proof/README.md)\n",
            "alpha/beta",
            ["zeta", "alpha", "alpha/beta", "irrationality-proof"],
        ),
        # A shortcut into the proof comes first, but the chapter's own link decides.
        (
            "New: [beta](irrationality-proof/beta/README.md).\n\n- [Zeta](zeta/README.md)\n"
            "- [Alpha](alpha/README.md)\n- [Irrationality proof](irrationality-proof/README.md)\n",
            "irrationality-proof/beta",
            ["zeta", "alpha", "irrationality-proof", "irrationality-proof/beta"],
        ),
    ),
)
def test_a_chapter_linked_only_through_its_sections_reads_at_that_link(
    tmp_path: Path, contents: str, section: str, chapters: list[str]
) -> None:
    project = _book_order_project(tmp_path)
    roadmap = project / "blueprint/roadmap"
    (roadmap / "README.md").write_text(f"---\n---\n\n# Roadmap\n\n{contents}", encoding="utf-8")
    (roadmap / section).mkdir()
    (roadmap / section / "README.md").write_text("---\n---\n\n# Beta\n\nA section.\n", encoding="utf-8")
    out = tmp_path / "out"

    render_site(project / "blueprint", out, lean_root=project)

    assert _summary_chapters(out) == chapters


@pytest.mark.parametrize(
    ("alpha_depends", "chapters"),
    (
        # The proof rests on alpha and omega, so it reads after both.
        ("", ["zeta", "alpha", "omega", "irrationality-proof"]),
        # Alpha and the proof also rest on each other; omega is free, then the
        # cycle is broken by id.
        ("- [Proof](../irrationality-proof/second.md)\n", ["zeta", "omega", "alpha", "irrationality-proof"]),
    ),
)
def test_unlinked_chapters_read_after_the_chapters_they_rest_on(
    tmp_path: Path, alpha_depends: str, chapters: list[str]
) -> None:
    project = _book_order_project(tmp_path)
    roadmap = project / "blueprint/roadmap"
    (roadmap / "README.md").write_text("---\n---\n\n# Roadmap\n\n- [Zeta](zeta/README.md)\n", encoding="utf-8")
    (roadmap / "omega").mkdir()
    (roadmap / "omega/README.md").write_text("---\n---\n\n# Omega\n\n- [First](first.md)\n", encoding="utf-8")
    write_annotated(
        roadmap / "omega/first.md",
        "---\ndeclaration: theorem\n---\n\n# Omega first\n\nA result.\n",
    )
    proof = roadmap / "irrationality-proof/first.md"
    proof.write_text(
        proof.read_text(encoding="utf-8").rstrip() + "\n- [Omega](../omega/first.md)\n", encoding="utf-8"
    )
    if alpha_depends:
        second = roadmap / "alpha/second.md"
        second.write_text(
            second.read_text(encoding="utf-8") + f"\n## Depends on\n\n{alpha_depends}", encoding="utf-8"
        )
    out = tmp_path / "out"

    render_site(project / "blueprint", out, lean_root=project)

    assert _summary_chapters(out) == chapters


def test_a_cycle_releases_a_sibling_on_it_not_one_waiting_behind_it() -> None:
    # A rests on C; B and C rest on each other.
    assert _dependency_sorted(["A", "B", "C"], {"C": {"A", "B"}, "B": {"C"}}) == ["B", "C", "A"]


@pytest.mark.parametrize(
    "variant",
    ("as-written", "landing-shortcut", "only-zeta-linked", "no-landing-page", "unlinked-scope", "unlisted-result"),
)
def test_the_reading_order_runs_down_each_page_and_across_chapters(tmp_path: Path, variant: str) -> None:
    """A landing-page shortcut does not reorder the book. A page or result
    its parent does not list follows the listed ones, as one run."""
    project = _book_order_project(tmp_path)
    blueprint = project / "blueprint"
    roadmap = blueprint / "roadmap"
    pages = ["zeta", "alpha", "irrationality-proof"]
    theorem = "---\ndeclaration: theorem\n---\n\n# {}\n\nA result.\n"
    if variant == "landing-shortcut":
        (blueprint / "README.md").write_text(
            "---\nkind: blueprint\n---\n\n# Overview\n\nNew: [the proof](roadmap/irrationality-proof/README.md).\n\n"
            "- [Roadmap](roadmap/README.md)\n",
            encoding="utf-8",
        )
    elif variant == "only-zeta-linked":
        (roadmap / "README.md").write_text("---\n---\n\n# Roadmap\n\n- [Zeta](zeta/README.md)\n", encoding="utf-8")
    elif variant == "no-landing-page":
        (blueprint / "README.md").unlink()
    elif variant == "unlinked-scope":
        (roadmap / "zeta/beta").mkdir()
        (roadmap / "zeta/beta/README.md").write_text(
            "---\n---\n\n# Beta\n\n- [B2](b2.md)\n- [B1](b1.md)\n", encoding="utf-8"
        )
        for name in ("b1", "b2"):
            write_annotated(roadmap / "zeta/beta" / f"{name}.md", theorem.format(name))
        pages.insert(1, "zeta/beta")
    elif variant == "unlisted-result":
        write_annotated(roadmap / "zeta/third.md", theorem.format("Zeta third"))
    out = tmp_path / "out"

    render_site(blueprint, out, lean_root=project)

    # The search index reads the statements in the order the pages show them.
    statements = [
        node_id
        for page in pages
        for node_id in re.findall(
            r'<div class="bp-thmwrapper [^"]*" data-autoform-node-id="([^"]+)"',
            (out / "wiki" / page / "README.md").read_text(encoding="utf-8"),
        )
    ]
    assert len(statements) == 6 + (variant == "unlisted-result") + 2 * (variant == "unlinked-scope")
    index = json.loads((out / "dependencies/index.json").read_text(encoding="utf-8"))
    assert [node["id"] for node in index["nodes"] if node["id"] in statements] == statements
    if variant == "landing-shortcut":
        # The nav reads the book in order: the shortcut does not move it.
        assert _summary_chapters(out) == ["zeta", "alpha", "irrationality-proof"]
        # A wiki has no single next page, so no page links a previous or next one.
        assert not any("bp-book-nav" in page.read_text(encoding="utf-8") for page in out.rglob("*.md"))


def test_nodes_on_pages_outside_the_book_follow_one_page_at_a_time(tmp_path: Path) -> None:
    """Dependency order interleaves the two pages; each still reads as one run."""
    first, second = tmp_path / "p.md", tmp_path / "q.md"
    nodes = {
        "x1": Node("x1", "x1", first, ()),
        "x2": Node("x2", "x2", first, ("y1",)),
        "y1": Node("y1", "y1", second, ()),
        "y2": Node("y2", "y2", second, ()),
    }
    targets = {node_id: (node.path, node_id) for node_id, node in nodes.items()}
    positions = {"x1": 0, "x2": 1, "y1": 0, "y2": 1}

    order = render_module._reading_order(Graph(tmp_path, nodes), targets, [], positions)

    assert order == ["x1", "x2", "y1", "y2"]


def test_a_root_article_and_search_share_its_generated_canonical_book_route(tmp_path: Path) -> None:
    """Even without an authored contents page, search opens the generated full
    chapter and exact theorem anchor, not a second explorer-only page."""
    project = _project(tmp_path)
    (project / "blueprint/roadmap/README.md").unlink()
    out = tmp_path / "out"

    render_site(project / "blueprint", out, lean_root=project)

    index = json.loads((out / "dependencies/index.json").read_text(encoding="utf-8"))
    top = {node["id"]: node for node in index["nodes"]}["top"]
    assert "url" not in top  # Its route reaches the statement; no context link is repeated.
    assert top["route"] == "../wiki/index.html#top"
    assert top["scope"] == "roadmap"
    chapter = (out / "wiki/README.md").read_text(encoding="utf-8")
    assert 'data-autoform-node-id="top"' in chapter and 'id="top"' in chapter
    assert 'data-page-href="index.html"' in chapter
    assert 'class="bp-reading-source"' in chapter and 'class="bp-dag-viewer"' in chapter
    assert "The main result." in chapter
    assert "bp-context-link" not in chapter
    # The root leaves' chapter is still the book's contents, where explorer trails start.
    project_view = json.loads((out / "dependencies.json").read_text(encoding="utf-8"))["view"]
    assert project_view["breadcrumbs"][0] == {"label": "Book", "url": "wiki/index.html"}


def test_without_its_readme_the_roadmaps_page_names_the_roadmap_after_home_in_its_frame(tmp_path: Path) -> None:
    """With no roadmap/README.md the roadmap is no node, and the book names it after Home from the page's payload,
    whose trail is Book, the roadmap's name and more, as with a README it names the roadmap's node. The frame's trail
    does the same: the roadmap is the current crumb on its page, and links the page on a statement's address."""
    project = _project(tmp_path)
    (project / "blueprint/roadmap/README.md").unlink()
    out = tmp_path / "out"

    render_site(project / "blueprint", out, lean_root=project)

    chapter = (out / "wiki/README.md").read_text(encoding="utf-8")
    home = '<li><a class="bp-dag-book" href="../index.html" tabindex="-1">Home</a></li>'
    assert re.findall(r'<nav class="bp-dag-breadcrumb"><ol>(.*?)</ol>', chapter) == [
        home + '<li aria-current="page">Roadmap</li>'
    ]
    (statements,) = re.findall(r"<template data-boot-statements>(.*?)</template>", chapter)
    assert statements.startswith(home + '<li><a href="index.html" tabindex="-1">Roadmap</a></li><li data-anchor="')
    (payload,) = re.findall(r'data-graph-src="([^"]+)"', chapter)
    trail = json.loads((out / "wiki" / unquote(payload)).read_text(encoding="utf-8"))["view"]["breadcrumbs"]
    assert [crumb["label"] for crumb in trail][:2] == ["Book", "Roadmap"], trail


def test_without_its_readme_or_a_statement_at_its_top_the_roadmap_has_no_page_and_no_trail_links_one(
    tmp_path: Path,
) -> None:
    """A note at the roadmap's top is a page of its own, not a card, so a roadmap without its README or a statement at
    its top has no page. Book leads home, and the roadmap's crumb links nothing, in the note's payload as in its frame.
    The payload named roadmap/index.html, a page render never wrote, and the book lent that link to the roadmap's
    crumb."""
    project = _project(tmp_path)
    roadmap = project / "blueprint/roadmap"
    for name in ("README.md", "base.md", "top.md"):
        (roadmap / name).unlink()
    (roadmap / "intro.md").write_text("# Introduction\n\nWhere to start.\n", encoding="utf-8")
    (roadmap / "algebra").mkdir()
    (roadmap / "algebra/README.md").write_text("# Algebra\n\n- [Lemma](lemma.md)\n", encoding="utf-8")
    write_annotated(roadmap / "algebra/lemma.md", "---\ndeclaration: lemma\n---\n\n# Lemma\n\nA lemma.\n")
    out = tmp_path / "out"

    render_site(project / "blueprint", out, lean_root=project)

    assert out / "wiki/index.html" not in _published_pages(out)
    note = (out / "wiki/intro.md").read_text(encoding="utf-8")
    (frame,) = re.findall(r'<nav class="bp-dag-breadcrumb"><ol>(.*?)</ol>', note)
    home = '<li><a class="bp-dag-book" href="../index.html" tabindex="-1">Home</a></li>'
    assert frame.startswith(home + "<li>Roadmap</li>"), frame
    (payload,) = re.findall(r'data-graph-src="([^"]+)"', note)
    trail = json.loads((out / "wiki" / unquote(payload)).read_text(encoding="utf-8"))["view"]["breadcrumbs"]
    book = Path(os.path.normpath((out / "wiki" / unquote(payload)).parent / trail[0]["url"]))
    assert (trail[0]["label"], book, trail[1]) == ("Book", out / "index.html", {"label": "Roadmap", "url": None}), trail


def test_a_node_that_is_the_current_page_links_as_a_bare_fragment(tmp_path: Path) -> None:
    """A container article has no anchor of its own, and an empty href would
    drop the link, so its own page links to the top of itself."""
    from autoform_cli.ui.render import _anchored_links

    page = tmp_path / "chapter" / "README.md"

    assert _anchored_links({"chapter": (page, ""), "chapter/x": (page, "x")}, page) == {
        "chapter": "#",
        "chapter/x": "#x",
    }


def _conditional_project(tmp_path: Path, policy: str) -> Path:
    """`_project` with Top proved from an open statement, under the given policy."""
    project = _project(tmp_path)
    roadmap = project / "blueprint" / "roadmap"
    (roadmap / "README.md").write_text(
        f"---\nopen_statements: {policy}\n---\n\n# Roadmap\n\n"
        "## Definitions\n\n- [Base](base.md)\n\n"
        "## Results\n\n- [Open](open.md)\n- [Top](top.md)\n",
        encoding="utf-8",
    )
    (project / "Project" / "Open.lean").write_text(
        "namespace Project\n\ntheorem openStatement : True := sorry\n\nend Project\n", encoding="utf-8"
    )
    write_annotated(
        roadmap / "open.md",
        "---\ndeclaration: theorem\nstatement: formalized\nlean: Project.openStatement\n---\n\n"
        "# Open\n\nA statement whose proof is still sorry.\n\n## Depends on\n\n- [Base](base.md)\n",
    )
    top = roadmap / "top.md"
    top.write_text(
        top.read_text(encoding="utf-8") + "\n## Proof depends on\n\n- [Open](open.md)\n", encoding="utf-8"
    )
    return project


def test_a_conditional_proof_names_the_open_statements_it_assumes(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    # The Lean row is the fallback for a declaration without a source link, and
    # on CI the Actions environment would supply the coordinates for one.
    for variable in ("GITHUB_REPOSITORY", "GITHUB_SERVER_URL", "GITHUB_SHA"):
        monkeypatch.delenv(variable, raising=False)
    project = _conditional_project(tmp_path, "allowed")
    # Not mathlib: true, yet its Mathlib name is shown too.
    _edit(project / "blueprint/roadmap/top.md", "discussion: 42\n", "discussion: 42\nmathlib_declaration: add_comm\n")

    render_site(project / "blueprint", tmp_path / "out", lean_root=project, repository_url="", ref="")
    page = (tmp_path / "out/wiki/README.md").read_text(encoding="utf-8")
    top = page[page.index('id="top"'):]

    assert '<div class="bp-thmwrapper theorem-style-plain bp-conditional" data-autoform-node-id="top"' in page
    assert 'role="img" aria-label="conditionally proved"' in top
    assert "bp-mark-label" not in top
    assert (
        '<span class="bp-key">Assumes</span><span class="bp-value">'
        '<a class="bp-ref bp-ref-can_prove" href="#open">Open</a>'
        " (open statements without a recorded Lean proof)</span>"
    ) in top
    # Only the conditional proof carries the row; the open statement assumes nothing.
    assert page.count('<span class="bp-key">Assumes</span>') == 1
    # The row follows the Lean and Mathlib rows and precedes Discussion.
    meta = top[top.index('<div class="bp-meta">'):top.index('<details class="bp-dependencies">')]
    assert re.findall(r'<span class="bp-key">([^<]+)</span>', meta) == ["Lean", "Mathlib", "Assumes", "Discussion"]


def test_an_unfinished_status_mark_is_a_ring_and_not_a_finished_dot(tmp_path: Path) -> None:
    # Without its word, the heading mark must still tell a statement still to
    # prove from a finished one in a near-identical colour: the states with a
    # white fill take a ring, as the explorer's swatches leave them unfilled.
    project = _conditional_project(tmp_path, "allowed")
    render_site(project / "blueprint", tmp_path / "out", lean_root=project, repository_url="", ref="")
    page = (tmp_path / "out/wiki/README.md").read_text(encoding="utf-8")

    def mark(node_id: str) -> tuple[str, str]:
        box = page[page.index(f'data-autoform-node-id="{node_id}"'):]
        found = re.search(r'<span class="bp-mark" role="img" aria-label="([^"]+)"[^>]*>([^<]+)</span>', box)
        assert found is not None, node_id
        return found[1], found[2]

    assert mark("open") == ("ready to prove", "○")
    assert mark("top") == ("conditionally proved", "●")


def test_the_strict_policy_shows_the_same_proof_as_proved_with_no_assumptions(tmp_path: Path) -> None:
    project = _conditional_project(tmp_path, "forbidden")

    render_site(project / "blueprint", tmp_path / "out", lean_root=project)
    page = (tmp_path / "out/wiki/README.md").read_text(encoding="utf-8")

    assert '<div class="bp-thmwrapper theorem-style-plain bp-proved" data-autoform-node-id="top"' in page
    assert '<span class="bp-key">Assumes</span>' not in page


@pytest.mark.parametrize(
    ("dropped", "why"),
    [
        ("proof: formalized\n", "Everything it uses is in Lean, so its Lean proof can start."),
        (
            "statement: formalized\nproof: formalized\n",
            "Everything its statement uses is in Lean, so its Lean statement can be written now.",
        ),
    ],
)
def test_next_up_explains_readiness_without_naming_a_policy(tmp_path: Path, dropped: str, why: str) -> None:
    project = _project(tmp_path)
    edit_annotated(project / "blueprint" / "roadmap" / "top.md", dropped, "")

    render_site(project / "blueprint", tmp_path / "out", lean_root=project)
    landing = (tmp_path / "out/README.md").read_text(encoding="utf-8")

    assert '<div class="bp-next-target" data-autoform-node-id="top">' in landing
    assert f'<div class="bp-next-why">{why}</div>' in landing


@pytest.mark.parametrize(
    ("section", "statement", "chapter", "dependencies"),
    [
        (
            "chapter",
            "wiki/chapter/index.html#deep",
            "wiki/chapter/index.html",
            "wiki/chapter/index.html#node=chapter%2Fdeep",
        ),
        (
            "chapter/part",
            "wiki/chapter/part/index.html#deep",
            "wiki/chapter/index.html",
            "wiki/chapter/part/index.html#node=chapter%2Fpart%2Fdeep",
        ),
    ],
    ids=["chapter", "nested-section"],
)
def test_next_up_links_the_published_statement_and_chapter(
    tmp_path: Path, section: str, statement: str, chapter: str, dependencies: str
) -> None:
    """MkDocs publishes a chapter's ``README.md`` as ``index.html``.

    The card is the landing page's way into the book, so a link to
    ``README.html``, or to the top-level chapter of a result placed in a nested
    section, left the reader on a 404. Its dependencies link selects the result
    on its page, where the old dependency pages only redirect.
    """
    project = _project(tmp_path)
    roadmap = project / "blueprint/roadmap"
    parts = section.split("/")
    for depth in range(len(parts)):
        folder = roadmap.joinpath(*parts[: depth + 1])
        folder.mkdir()
        child = f"- [Part]({parts[depth + 1]}/README.md)\n" if depth + 1 < len(parts) else "- [Deep](deep.md)\n"
        (folder / "README.md").write_text(f"# {parts[depth].title()}\n\n{child}", encoding="utf-8")
    write_annotated(
        roadmap.joinpath(*parts, "deep.md"),
        "---\ndeclaration: theorem\n---\n\n# Deep\n\nA result still to state.\n",
    )
    if len(parts) > 1:
        # An article of its own gives the top-level chapter the page the card links.
        with (roadmap / parts[0] / "README.md").open("a", encoding="utf-8") as readme:
            readme.write("- [Other](other.md)\n")
        write_annotated(
            roadmap / parts[0] / "other.md",
            "---\ndeclaration: theorem\n---\n\n# Other\n\nUses the deep result.\n\n## Depends on\n\n- [Deep](part/deep.md)\n",
        )
    out = tmp_path / "out"

    render_site(project / "blueprint", out, lean_root=project)

    landing = (out / "README.md").read_text(encoding="utf-8")
    start = landing.index('<div class="bp-next-target"')
    card = landing[start : landing.index("</div></div>", landing.index("bp-next-actions", start))]
    assert f'data-autoform-node-id="{section}/deep"' in card
    assert f'<div class="bp-next-title"><a href="{statement}">Deep</a></div>' in card
    assert f'<a href="{chapter}">Chapter</a>' in card
    assert f'<a href="{dependencies}">Dependencies</a>' in card
    published = _published_pages(out)
    for href in re.findall(r'href="([^"]+)"', card):
        assert Path(os.path.normpath(out / unquote(href.partition("#")[0]))) in published, href


def test_next_up_is_the_first_ready_result_in_book_order(tmp_path: Path) -> None:
    """Dependency order would pick alpha/first; the book opens with zeta and
    lists its second result first."""
    project = _book_order_project(tmp_path)

    render_site(project / "blueprint", tmp_path / "out", lean_root=project)

    landing = (tmp_path / "out/README.md").read_text(encoding="utf-8")
    assert '<div class="bp-next-target" data-autoform-node-id="zeta/second">' in landing


def _statement_box(page: str, node_id: str) -> str:
    start = page.index('<div class="bp-thmcontent"', page.index(f'data-autoform-node-id="{node_id}"'))
    return page[start : page.index("</div>", start)]


def _authored_body_elements(element):
    pending = [element]
    while pending:
        current = pending.pop()
        if "bp-body-link-validation" in current.get("class", "").split():
            assert "hidden" in current.attrib
            continue
        yield current
        pending.extend(reversed(list(current)))


def test_compact_comparisons_keep_later_statements_and_proof_notes(tmp_path: Path) -> None:
    project = _project(tmp_path)
    base = project / "blueprint/roadmap/base.md"
    top = project / "blueprint/roadmap/top.md"
    base.write_text(base.read_text().replace(
        "The base object.", "For $a<b>c$, use [the result][ref].\n\n## Sources\n\n[ref]: <top.md>"
    ))
    top.write_text(top.read_text().replace(
        "The main result.", "Use only r<n.\n\n## Proof sketch\n\nFor $i<ell$, continue the proof."
    ))
    authored = {path: path.read_bytes() for path in (base, top)}

    render_site(project / "blueprint", tmp_path / "out", lean_root=project)
    page = (tmp_path / "out/wiki/README.md").read_text()
    # Use the real configured Markdown converter. Merely finding the cards in
    # generated Markdown misses the silent loss during md_in_html extraction.
    rendered = site_converter().convert(page + '\n<nav id="following-chapter">Next</nav>\n')
    tree = html5lib.parse(rendered, treebuilder="etree", namespaceHTMLElements=False)
    assert [el.get("id") for el in tree.iter() if "bp-thmheading" in el.get("class", "").split()] == ["base", "top"]
    assert any(el.get("id") == "following-chapter" for el in tree.iter())
    assert ["".join(el.itertext()) for el in tree.iter() if "arithmatex" in el.get("class", "").split()] == [
        r"\(a<b>c\)", r"\(i<ell\)",
    ]
    assert "Use only r<n." in "".join(tree.itertext())
    assert any(el.tag == "a" and el.get("href") == "#top" and el.text == "the result" for el in tree.iter())
    assert all(path.read_bytes() == original for path, original in authored.items())


@pytest.mark.parametrize(("affected", "defined_in"), [
    ("statement", "notes"), ("notes", "notes"),
    ("statement", "statement"), ("notes", "statement"), ("neither", "notes"),
])
def test_body_protection_shares_references_in_both_directions(
    tmp_path: Path, affected: str, defined_in: str,
) -> None:
    project = _project(tmp_path)
    top = project / "blueprint/roadmap/top.md"
    statement = "See [paper][ref] and ![diagram][figure]."
    notes = "A proof using [support][aux] and ![diagram][figure]."
    if affected == "statement":
        statement = "For r<n, " + statement
    elif affected == "notes":
        notes = "For r < n, continue. " + notes
    definitions = (
        '[ref]: https://example.invalid/paper "Paper title"\n'
        '[figure]: https://example.invalid/figure.svg "Figure title"\n'
        '[aux]: https://example.invalid/support "Support title"'
    )
    source = top.read_text().replace(
        "The main result.", statement + ("\n\n" + definitions if defined_in == "statement" else "")
    ).replace(
        "## Sources\n\n- [Paper](../sources.md)",
        "## Proof sketch\n\n" + notes + "\n\n## Sources\n\n"
        + (definitions if defined_in == "notes" else "Definitions are recorded with the statement."),
    )
    top.write_text(source)
    original = top.read_bytes()
    render_site(project / "blueprint", tmp_path / "out", lean_root=project)
    chapter = (tmp_path / "out/wiki/README.md").read_text()
    if affected == "neither":
        # An unaffected article still leaves its ordinary Markdown/definitions
        # for the final site conversion rather than preconverting its chunks.
        assert statement in chapter and '[ref]: https://example.invalid/paper "Paper title"' in chapter
    tree = html5lib.parse(site_converter().convert(chapter), treebuilder="etree", namespaceHTMLElements=False)
    card = next(el for el in tree.iter() if el.get("data-autoform-node-id") == "top")
    content = next(el for el in card.iter() if "bp-thmcontent" in el.get("class", "").split())
    proof = next(el for el in card.iter() if "bp-thmnotes" in el.get("class", "").split())
    assert [(el.text, el.get("href"), el.get("title")) for el in content.iter("a")] == [
        ("paper", "https://example.invalid/paper", "Paper title"),
    ]
    assert [(el.get("alt"), el.get("src"), el.get("title")) for el in content.iter("img")] == [
        ("diagram", "https://example.invalid/figure.svg", "Figure title"),
    ]
    assert [(el.text, el.get("href"), el.get("title")) for el in proof.iter("a")] == [
        ("support", "https://example.invalid/support", "Support title"),
    ]
    assert [(el.get("alt"), el.get("src"), el.get("title")) for el in proof.iter("img")] == [
        ("diagram", "https://example.invalid/figure.svg", "Figure title"),
    ]
    assert "[paper][ref]" not in "".join(content.itertext())
    assert "[support][aux]" not in "".join(proof.itertext())
    assert top.read_bytes() == original


@pytest.mark.parametrize("authored", [
    "A `r<n` code span and ``a`<b`` followed by prose r<n.",
    "```text\n$a<b$\n<!-- unclosed comment inside code\n```\n\nThen r<n.",
    "~~~~text\na<b\n```\n~~~~~\n\nThen r<n.",
    "An example:\n\n    a<b\n    c<d\n\nThen r<n.",
    "- An example:\n\n        a<b\n        c<d\n\nThen r<n.",
    "> An example:\n>\n>     a<b\n>     c<d\n\nThen r<n.",
    "- A list item.\n\n    A continuation uses $a<b$.\n\nThen r<n.",
    '<span title="a<b" data-example="`">HTML</span> and <!-- r<n --> prose r<n.',
    '<!DOCTYPE html>\n\nThen r<n.',
    '<?processing <!-- inside a processing instruction ?>\n\nThen r<n.',
    '<script>if (a<b) { console.log("<span>"); }</script>\n\nThen r<n.',
    '<https://example.invalid> and <reader@example.invalid>; [paper](<relative.md>).\n\nThen r<n.',
    '<a href="raw.md">Raw HTML link</a> and [paper](<relative.md>); then r<n.',
    '[paper][ref].\n\n[ref]: <relative.md>\n\nThen r<n.',
    r'For \(a<b\), compare r&lt;n and r < n.' + '\n\n$$a<b>c$$\n',
])
def test_body_protection_preserves_code_html_links_and_math(authored: str) -> None:
    protected = _protect_markdown_in_html(authored)
    # Duplicate the body: two comparisons can leave more than one unclosed
    # div, so the parser loses the entire suffix rather than repairing one.
    cards = "".join(
        f'<div class="bp-thmwrapper" id="card-{index}" markdown="1">\n'
        f'<div class="bp-thmcontent" markdown="1">\n\n{protected}\n\n</div>\n</div>\n'
        for index in range(2)
    )
    actual = html5lib.parse(site_converter().convert(cards), treebuilder="etree", namespaceHTMLElements=False)
    bodies = [el for el in actual.iter() if "bp-thmcontent" in el.get("class", "").split()]
    assert len(bodies) == 2
    # MkDocs rewrites parsed Markdown page links; raw HTML links keep their
    # authored destination. These fixtures exercise both on the same page.
    expected = authored.replace(
        "](<relative.md>)", "](<relative.html>)"
    ).replace("[ref]: <relative.md>", "[ref]: <relative.html>")
    reference_body = html5lib.parseFragment(
        site_converter().convert(expected), treebuilder="etree", namespaceHTMLElements=False
    )

    def signature(element):
        # HTML whitespace collapses outside code. Preserve exact code and TeX,
        # as well as actual tag/attribute structure and link destinations.
        return [(el.tag, dict(el.attrib),
                 "".join(el.itertext()) if el.tag in {"code", "pre", "script"}
                 or "arithmatex" in el.get("class", "").split()
                 else " ".join("".join(el.itertext()).split()))
                for el in _authored_body_elements(element) if el is not element]

    for body in bodies:
        assert signature(body) == signature(reference_body)


def test_body_protection_keeps_page_wide_heading_ids() -> None:
    fragment = _protect_markdown_in_html("###### Sources\n\nFor $a<b$, cite the source.")
    explicit = _protect_markdown_in_html("###### Setting {#chosen}\n\nFor $a<b$, continue.")
    # Inner conversion keeps explicit IDs and lets the final converter assign
    # each generated heading ID in its actual chapter-wide namespace.
    assert 'id="sources"' not in fragment
    assert 'id="chosen"' in explicit
    page = "# Sources\n\n" + "".join(
        f'<div class="bp-thmwrapper" markdown="1">\n{body}\n</div>\n'
        for body in (fragment, fragment, explicit)
    )
    tree = html5lib.parse(site_converter().convert(page), treebuilder="etree", namespaceHTMLElements=False)
    assert [el.get("id") for el in tree.iter() if el.tag in {"h1", "h6"}] == [
        "sources", "sources_1", "sources_2", "chosen",
    ]


def test_body_protection_preserves_original_validation_urls_and_link_kinds() -> None:
    body = (
        "For r < n, see [paper](<notes A(b.md?print=1#chosen>) "
        "and ![diagram](<fig A(b.svg?print=1#symbol>). "
        '<a href="raw.md#raw">Raw HTML</a>.'
    )
    protected = _protect_markdown_in_html(body)
    tree = html5lib.parseFragment(
        site_converter().convert(f'<div markdown="1">\n\n{protected}\n\n</div>'),
        namespaceHTMLElements=False,
    )
    witness = next(el for el in tree.iter() if "bp-body-link-validation" in el.get("class", "").split())
    assert "hidden" in witness.attrib
    assert [(el.tag, el.get("href", el.get("src"))) for el in witness.iter() if el.tag in {"a", "img"}] == [
        ("a", "notes A(b.md?print=1#chosen"), ("img", "fig A(b.svg?print=1#symbol"),
    ]
    assert [(el.tag, el.get("href", el.get("src")))
            for el in _authored_body_elements(tree) if el.tag in {"a", "img"}] == [
        ("a", "notes A(b.html?print=1#chosen"), ("img", "fig A(b.svg?print=1#symbol"),
        ("a", "raw.md#raw"),
    ]


def test_body_protection_reuses_one_converter_but_starts_each_chunk_afresh(monkeypatch: pytest.MonkeyPatch) -> None:
    # A chunk's links to check do not follow it into the next chunk, which has none.
    assert "bp-body-link-validation" in _protect_markdown_in_html("For r < n, see [paper](notes.md).")
    assert "bp-body-link-validation" not in _protect_markdown_in_html("For r < n, see nothing.")
    # Nor do its reference definitions.
    _protect_markdown_in_html("For r < n, see [paper][ref].\n\n[ref]: https://example.invalid/paper")
    assert "example.invalid" not in _protect_markdown_in_html("For r < n, see [paper][ref].")
    # A conversion that fails midway leaves no half-used converter behind.
    converter = markdown_html_module._body_converter()

    def fail(text: str) -> str:
        raise RuntimeError("midway")

    monkeypatch.setattr(converter, "convert", fail)
    with pytest.raises(RuntimeError, match="midway"):
        _protect_markdown_in_html("For r < n, fail.")
    assert markdown_html_module._body_converter() is not converter
    assert "again" in _protect_markdown_in_html("For r < n, again.")


@pytest.mark.parametrize(("body", "files", "warning"), [
    ("For r < n, see [missing](missing.md).", {}, "not found among documentation files"),
    ("For r < n, see [malformed](../sources/a%00.md).", {}, "not found among documentation files"),
    ("For r < n, see [target](target.md#missing).", {"target.md": "# Actual\n"}, "anchor '#missing'"),
    ("For r < n, see [self](#missing).", {}, "no such anchor on this page"),
    ("For r < n, see ![image](missing.svg).", {}, "not found among documentation files"),
    (
        "For r < n, see [target](<Some (field).md?print=1#actual>).",
        {"Some (field).md": "# Actual\n"}, None,
    ),
    ("For r < n, see ![image](asset.svg).", {"asset.svg": '<svg xmlns="http://www.w3.org/2000/svg"/>'}, None),
    # Checked before unescaping, the target held an escape placeholder and was never found.
    (r"For $r<n$, see [target](other\_ch.md).", {"other_ch.md": "# Actual\n"}, None),
    ('For r < n, see <a href="missing.md">raw HTML</a>.', {}, None),
])
def test_body_protection_retains_native_strict_link_validation(tmp_path: Path, caplog, body, files, warning) -> None:
    from mkdocs.commands.build import build
    from mkdocs.config import load_config
    from mkdocs.exceptions import Abort

    docs = tmp_path / "docs"
    docs.mkdir()
    protected = _protect_markdown_in_html(body)
    wrapper = (
        '# Review\n\n<div class="bp-thmwrapper" id="card" markdown="1">\n'
        '<div class="bp-thmcontent" markdown="1">\n\n'
        + protected + '\n\n</div>\n</div>\n'
    )
    (docs / "index.md").write_text(wrapper)
    for name, contents in files.items():
        (docs / name).write_text(contents)
    config = tmp_path / "mkdocs.yml"
    config.write_text(
        "site_name: Review\nstrict: true\nuse_directory_urls: false\nplugins: []\n"
        "markdown_extensions:\n  - md_in_html\n"
        "validation:\n  links:\n    anchors: warn\n"
    )
    caplog.set_level(logging.WARNING, logger="mkdocs")
    if warning:
        with pytest.raises(Abort, match="strict mode"):
            build(load_config(config_file=str(config)))
        assert any(warning in record.message for record in caplog.records)
    else:
        build(load_config(config_file=str(config)))

    tree = html5lib.parse(site_converter().convert(wrapper), treebuilder="etree", namespaceHTMLElements=False)
    content = next(el for el in tree.iter() if "bp-thmcontent" in el.get("class", "").split())
    expected = html5lib.parseFragment(site_converter().convert(body), namespaceHTMLElements=False)
    # Native validation records do not add visible text, headings, layout or
    # keyboard destinations. Raw HTML links do not get Markdown witnesses.
    assert " ".join("".join(content.itertext()).split()) == " ".join("".join(expected.itertext()).split())
    witnesses = [el for el in content.iter() if "bp-body-link-validation" in el.get("class", "").split()]
    for witness in witnesses:
        assert "hidden" in witness.attrib
        assert " ".join("".join(witness.itertext()).split()) == ""
        assert all(el.get("id") is None for el in witness.iter())
    assert [el.get("id") for el in tree.iter() if el.get("id")] == ["review", "card"]
    if "raw HTML" in body:
        assert witnesses == []
    else:
        assert len(witnesses) == 1


def test_a_statement_keeps_its_subheadings_inside_the_theorem(tmp_path: Path) -> None:
    project = _project(tmp_path)
    write_annotated(
        project / "blueprint/roadmap/top.md",
        "---\ndeclaration: theorem\nlean: Project.top\n---\n\n"
        "# Top\n\nThe main result.\n\n### Setting\n\nThe hypotheses.\n\n"
        "## Sources\n\nA citation.\n\n## Depends on\n\n- [Base](base.md)\n",
    )
    render_site(project / "blueprint", tmp_path / "out", lean_root=project)
    page = (tmp_path / "out/wiki/README.md").read_text(encoding="utf-8")
    box = _statement_box(page, "top")

    assert "The main result." in box and "The hypotheses." in box
    # Demoted like every other heading a node brings onto the chapter page.
    assert "###### Setting" in box
    assert "\n### Setting" not in page
    assert "A citation." not in box
    assert page.index("###### Setting") < page.index('<h6 data-search-exclude="1" markdown="1">Sources</h6>')
    assert "## Depends on" not in page


def test_a_hidden_heading_does_not_cut_a_statement_short(tmp_path: Path) -> None:
    project = _project(tmp_path)
    write_annotated(
        project / "blueprint/roadmap/top.md",
        "---\ndeclaration: theorem\nlean: Project.top\n---\n\n"
        "# Top\n\nThe main result.\n\n<!--\n## Draft\n-->\n\nIts second sentence.\n\n"
        "## Depends on\n\n- [Base](base.md)\n",
    )
    render_site(project / "blueprint", tmp_path / "out", lean_root=project)
    box = _statement_box((tmp_path / "out/wiki/README.md").read_text(encoding="utf-8"), "top")

    assert "The main result." in box and "Its second sentence." in box


def test_neither_dependency_section_is_republished(tmp_path: Path) -> None:
    project = _project(tmp_path)
    write_annotated(
        project / "blueprint/roadmap/top.md",
        "---\ndeclaration: theorem\nlean: Project.top\n---\n\n# Top\n\nThe main result.\n\n"
        "## Depends on\n\nStatement prerequisites.\n\n## Proof depends on\n\n- [Base](base.md)\n\n"
        "## Sources\nA citation.\n",
    )
    render_site(project / "blueprint", tmp_path / "out", lean_root=project)
    page = (tmp_path / "out/wiki/README.md").read_text(encoding="utf-8")

    assert "Statement prerequisites." not in page
    assert "Proof depends on" not in page
    assert '<h6 data-search-exclude="1" markdown="1">Sources</h6>' in page and "A citation." in page


def test_prose_above_the_title_is_published_in_the_theorem(tmp_path: Path) -> None:
    project = _project(tmp_path)
    write_annotated(
        project / "blueprint/roadmap/top.md",
        "---\ndeclaration: theorem\nlean: Project.top\n---\n\n"
        "A lead-in sentence.\n\n# Top\n\nThe main result.\n\n## Depends on\n\n- [Base](base.md)\n",
    )
    render_site(project / "blueprint", tmp_path / "out", lean_root=project)
    box = _statement_box((tmp_path / "out/wiki/README.md").read_text(encoding="utf-8"), "top")

    assert "A lead-in sentence." in box and "The main result." in box


def test_a_statement_written_below_a_section_is_still_published(tmp_path: Path) -> None:
    project = _project(tmp_path)
    write_annotated(
        project / "blueprint/roadmap/top.md",
        "---\ndeclaration: theorem\nlean: Project.top\n---\n\n"
        "## Sources\n\nA citation.\n\n# Top\n\nThe main result.\n\n## Depends on\n\n- [Base](base.md)\n",
    )
    render_site(project / "blueprint", tmp_path / "out", lean_root=project)
    page = (tmp_path / "out/wiki/README.md").read_text(encoding="utf-8")

    assert "The main result." in _statement_box(page, "top")
    assert "## Depends on" not in page


def test_finder_metadata_does_not_block_replacing_an_owned_publication(tmp_path: Path) -> None:
    project, output, _site = _published(tmp_path)
    # ._* is the extended-attribute file macOS writes beside a file on a non-APFS volume.
    finder_files = [output / ".DS_Store", output / "wiki" / ".DS_Store", output / "._README.md"]
    for path in finder_files:
        path.write_bytes(b"\x00\x00\x00\x01Bud1")

    render_site(project / "blueprint", output, lean_root=project)

    assert not any(path.exists() for path in finder_files)
    assert not _debris(tmp_path)


def test_metadata_files_macos_deletes_with_their_file_do_not_stop_the_deletion(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    project, output, _site = _published(tmp_path)
    finder_files = [output / "._README.md", output / "wiki" / "._README.md"]
    for path in finder_files:
        path.write_bytes(b"\x00\x05\x16\x07")
    unlink = os.unlink

    def gone_already(path, *, dir_fd=None) -> None:  # the kernel removed it with README.md
        unlink(path, dir_fd=dir_fd)
        if os.path.basename(path).startswith("._"):
            raise FileNotFoundError(errno.ENOENT, os.strerror(errno.ENOENT), path)

    monkeypatch.setattr(render_module.os, "unlink", gone_already)
    report = render_site(project / "blueprint", output, lean_root=project)

    assert report.warnings == []
    assert not any(path.exists() for path in finder_files)
    assert not _debris(tmp_path)


def test_a_manifest_that_lists_macos_metadata_still_replaces(tmp_path: Path) -> None:
    # An extended attribute set on a staged file, on a volume without native
    # ones, becomes a ._ file that the manifest then lists.
    project, output, _site = _published(tmp_path)
    manifest = json.loads((output / PUBLICATION_MANIFEST).read_text(encoding="utf-8"))
    manifest["files"]["._README.md"] = hashlib.sha256(b"\x00\x05\x16\x07").hexdigest()
    _manifest(output, json.dumps(manifest))
    (output / "._README.md").write_bytes(b"\x00\x05\x16\x07")

    render_site(project / "blueprint", output, lean_root=project)

    assert not (output / "._README.md").exists()
    assert not _debris(tmp_path)


@pytest.mark.parametrize("finder", [None, "file", "directory"])
def test_render_installs_into_an_existing_empty_directory(tmp_path: Path, finder: str | None) -> None:
    project = _project(tmp_path)
    output = tmp_path / "out"
    output.mkdir()
    if finder == "file":  # what Finder leaves in a folder emptied by hand
        (output / ".DS_Store").write_bytes(b"\x00\x00\x00\x01Bud1")
    elif finder == "directory":
        (output / ".DS_Store").mkdir()
        with pytest.raises(PublicationError, match="non-Autoform output directory"):
            render_site(project / "blueprint", output, lean_root=project)
        return

    render_site(project / "blueprint", output, lean_root=project)

    assert json.loads((output / PUBLICATION_MANIFEST).read_text(encoding="utf-8"))["complete"]
    assert not (output / ".DS_Store").exists()
    assert not _debris(tmp_path)


@pytest.mark.parametrize("portable", [False, True])
def test_checking_the_output_site_hashes_its_files_without_holding_them(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, portable: bool
) -> None:
    project = _project(tmp_path)
    (project / "blueprint/media").mkdir()
    # Any file the site publishes; a .png is copied as it is, whatever it holds.
    (project / "blueprint/media/plate.png").write_bytes(os.urandom(8 * 1024 * 1024))
    output = tmp_path / "out"
    render_site(project / "blueprint", output, lean_root=project)
    assert (output / "media/plate.png").is_file()
    if portable:
        monkeypatch.setattr(directory_binding_module, "DIRECTORY_BINDING_SUPPORTED", False)

    tracemalloc.start()
    try:
        render_module._destination_state(output)
        _, peak = tracemalloc.get_traced_memory()
    finally:
        tracemalloc.stop()

    # Read whole, the 8 MiB file would be held at once, as would read(n)'s 8 MiB
    # manifest buffer; chunked reads hold at most two read chunks at a time.
    assert peak < 4 * 1024 * 1024


def test_a_failed_render_leaves_the_previous_site_and_no_debris(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    project, output, site = _published(tmp_path)
    render_pages = render_module._render_pages

    def fail_after_writing(*args, **kwargs):
        render_pages(*args, **kwargs)
        raise OSError(errno.ENOSPC, "No space left on device")

    monkeypatch.setattr(render_module, "_render_pages", fail_after_writing)

    with pytest.raises(PublicationError, match="No space left on device; output was not changed"):
        render_site(project / "blueprint", output, lean_root=project)

    assert _tree(output) == site
    assert not _debris(tmp_path)


def test_a_site_whose_manifest_outgrew_the_old_limit_is_still_replaced(tmp_path: Path) -> None:
    # The manifest lists every site file, so it grows with the project; render
    # once refused to read one past 8 MiB and so to replace its own site.
    project, output, _site = _published(tmp_path)
    manifest = json.loads((output / "publication.json").read_text(encoding="utf-8"))
    manifest["padding"] = "x" * (8 * 1024 * 1024)
    (output / "publication.json").write_text(json.dumps(manifest), encoding="utf-8")

    render_site(project / "blueprint", output, lean_root=project)

    assert "padding" not in json.loads((output / "publication.json").read_text(encoding="utf-8"))
    assert not _debris(tmp_path)


@pytest.mark.parametrize(
    ("refused", "message"),
    [
        ("exchange", "is a mount point or in use; output was not changed"),
        ("backup", "Permission denied; output was not changed"),
        ("install", "Permission denied; output was not changed"),
    ],
)
def test_a_refused_commit_keeps_the_site_and_leaves_no_debris(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, refused: str, message: str
) -> None:
    project, output, site = _published(tmp_path)
    backup = site_output_module._backup(output)
    rename = os.rename

    def exchange(first: Path, second: Path) -> None:
        code = errno.EBUSY if refused == "exchange" else errno.ENOTSUP
        raise OSError(code, os.strerror(code))

    def refuse(source, target) -> None:
        if (refused == "backup" and Path(target) == backup) or (
            refused == "install" and Path(target) == output and Path(source) != backup
        ):
            raise OSError(errno.EACCES, os.strerror(errno.EACCES))
        rename(source, target)

    monkeypatch.setattr(site_output_module, "_exchange", exchange)
    monkeypatch.setattr(render_module.os, "rename", refuse)

    with pytest.raises(PublicationError, match=message):
        render_site(project / "blueprint", output, lean_root=project)

    assert _tree(output) == site
    assert not _debris(tmp_path)


@pytest.mark.parametrize("failure", [OSError(errno.EIO, "Input/output error"), KeyboardInterrupt()])
def test_an_uncertain_commit_keeps_the_previous_site(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, failure: BaseException
) -> None:
    project, output, site = _published(tmp_path)
    exchange = site_output_module._exchange

    def swap_then_fail(first: Path, second: Path) -> None:
        exchange(first, second)
        raise failure

    monkeypatch.setattr(site_output_module, "_exchange", swap_then_fail)

    with pytest.raises((PublicationError, KeyboardInterrupt)) as error:
        render_site(project / "blueprint", output, lean_root=project)

    [kept] = _debris(tmp_path)
    assert _tree(kept) == site
    assert isinstance(failure, KeyboardInterrupt) or f"{kept} may hold the previous site" in str(error.value)


@pytest.mark.parametrize("installed", [True, False])
def test_a_render_that_loses_a_race_refuses(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, installed: bool
) -> None:
    project = _project(tmp_path)
    output = tmp_path / "out"
    if installed:
        render_site(project / "blueprint", output, lean_root=project)
    render_pages = render_module._render_pages

    def race(*args, **kwargs):
        report = render_pages(*args, **kwargs)
        output.mkdir(exist_ok=True)
        (output / "README.md").write_text("written meanwhile\n", encoding="utf-8")
        return report

    monkeypatch.setattr(render_module, "_render_pages", race)

    with pytest.raises(PublicationError, match="changed during publication|refusing to overwrite"):
        render_site(project / "blueprint", output, lean_root=project)

    assert (output / "README.md").read_text(encoding="utf-8") == "written meanwhile\n"
    assert not _debris(tmp_path)


@pytest.mark.skipif(
    not hasattr(os, "geteuid") or os.geteuid() == 0,
    reason="root ignores directory write permission",
)
def test_an_unwritable_output_parent_is_reported_not_a_traceback(tmp_path: Path) -> None:
    project = _project(tmp_path)
    parent = tmp_path / "readonly"
    output = parent / "out"
    output.mkdir(parents=True)
    parent.chmod(0o555)
    try:
        with pytest.raises(PublicationError, match="needs write access to the output"):
            render_site(project / "blueprint", output, lean_root=project)
    finally:
        parent.chmod(0o755)

    assert not any(output.iterdir())


@pytest.mark.skipif(
    not hasattr(os, "geteuid") or os.geteuid() == 0,
    reason="root ignores directory read permission",
)
def test_an_output_parent_that_cannot_be_read_still_publishes(tmp_path: Path) -> None:
    project = _project(tmp_path)
    parent = tmp_path / "dropbox"
    parent.mkdir()
    output = parent / "out"
    parent.chmod(0o300)  # write and search, no read
    try:
        render_site(project / "blueprint", output, lean_root=project)
        render_site(project / "blueprint", output, lean_root=project)
    finally:
        parent.chmod(0o755)

    assert json.loads((output / PUBLICATION_MANIFEST).read_text(encoding="utf-8"))["complete"]
    assert not _debris(parent)


def test_a_ctrl_c_after_the_fallback_install_keeps_the_new_site(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    project, output, site = _published(tmp_path)
    _edit(project / "blueprint/roadmap/top.md", "The main result.", "Revised.")
    rename = os.rename

    def unsupported(first: Path, second: Path) -> None:
        raise OSError(errno.ENOTSUP, os.strerror(errno.ENOTSUP))

    def interrupt_after_install(source, target) -> None:
        rename(source, target)
        if Path(target) == output and Path(source).name.startswith(site_output_module._STAGE_PREFIX):
            raise KeyboardInterrupt

    monkeypatch.setattr(site_output_module, "_exchange", unsupported)
    monkeypatch.setattr(render_module.os, "rename", interrupt_after_install)
    with pytest.raises(KeyboardInterrupt):
        render_site(project / "blueprint", output, lean_root=project)
    monkeypatch.undo()

    assert "Revised." in (output / "wiki/README.md").read_text(encoding="utf-8")
    assert _tree(site_output_module._backup(output)) == site
    render_site(project / "blueprint", output, lean_root=project)  # retires the backup
    assert not _debris(tmp_path)


@pytest.mark.parametrize("code", sorted(site_output_module._UNSUPPORTED))
def test_without_an_atomic_exchange_render_replaces_through_a_backup(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, code: int
) -> None:
    project, output, _site = _published(tmp_path)
    _edit(project / "blueprint/roadmap/top.md", "The main result.", "Revised.")

    def unsupported(first: Path, second: Path) -> None:
        raise OSError(code, os.strerror(code))

    monkeypatch.setattr(site_output_module, "_exchange", unsupported)
    render_site(project / "blueprint", output, lean_root=project)

    assert "Revised." in (output / "wiki/README.md").read_text(encoding="utf-8")
    assert not _debris(tmp_path)


def test_the_next_render_finishes_an_interrupted_backup_commit(tmp_path: Path) -> None:
    project, output, site = _published(tmp_path)
    backup = site_output_module._backup(output)
    coverage = project / "blueprint/coverage/README.md"
    contract = coverage.read_text(encoding="utf-8")
    coverage.write_text("# Coverage\n", encoding="utf-8")
    for empty_output in (False, True):  # killed between the two renames; maybe an empty output since
        output.rename(backup)
        if empty_output:
            output.mkdir()
        with pytest.raises(PublicationError, match="coverage contract"):
            render_site(project / "blueprint", output, lean_root=project)
        assert _tree(output) == site and not backup.exists()

    coverage.write_text(contract, encoding="utf-8")
    shutil.copytree(output, backup)  # killed after the second rename instead
    render_site(project / "blueprint", output, lean_root=project)
    assert _tree(output) == site and not _debris(tmp_path)

    shutil.copytree(output, backup)
    (backup / "README.md").write_text("edited\n", encoding="utf-8")
    with pytest.raises(PublicationError, match="could not recover the previous site at .*by hand"):
        render_site(project / "blueprint", output, lean_root=project)
    assert (backup / "README.md").read_text(encoding="utf-8") == "edited\n" and _tree(output) == site


def test_a_partly_deleted_backup_does_not_block_the_render(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    project, output, site = _published(tmp_path)
    shutil.copytree(output, site_output_module._backup(output))  # killed after the second rename
    remove_tree = site_output_module._remove_tree
    removed: list[Path] = []

    def busy_once(path: Path) -> None:
        removed.append(path)
        if len(removed) == 1:  # the retired backup
            raise OSError(errno.EBUSY, os.strerror(errno.EBUSY))
        remove_tree(path)

    monkeypatch.setattr(site_output_module, "_remove_tree", busy_once)
    report = render_site(project / "blueprint", output, lean_root=project)

    assert (
        f"the previous site at {removed[0]} was only partly deleted: {os.strerror(errno.EBUSY)}; "
        "remove the rest by hand"
    ) in report.warnings
    assert _tree(output) == site


def test_a_file_saved_into_the_replaced_site_during_deletion_is_kept(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    project, output, _site = _published(tmp_path)
    rmtree = shutil.rmtree
    saved: list[Path] = []

    def save_meanwhile(path, *args, **kwargs) -> None:  # an editor whose cwd was the old output
        rmtree(path, *args, **kwargs)
        parent = Path(path).parent
        if not saved and parent.name.startswith(site_output_module._STAGE_PREFIX):
            saved.append(parent / "notes.md")
            saved[0].write_text("draft\n", encoding="utf-8")

    monkeypatch.setattr(site_output_module.shutil, "rmtree", save_meanwhile)
    report = render_site(project / "blueprint", output, lean_root=project)

    assert saved[0].read_text(encoding="utf-8") == "draft\n"
    assert any(f"{saved[0].parent} was only partly deleted" in warning for warning in report.warnings)


def test_an_output_inside_the_vault_under_another_spelling_is_refused(tmp_path: Path) -> None:
    project = _project(tmp_path)
    if not (project / "BLUEPRINT").is_dir():
        pytest.skip("filesystem is case-sensitive")

    with pytest.raises(PublicationError, match="must be disjoint"):
        render_site(project / "blueprint", project / "BLUEPRINT" / "site", lean_root=project)

    assert not (project / "blueprint" / "site").exists()


def test_a_capable_filesystem_swaps_the_site_in_one_step(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    project, output, _site = _published(tmp_path)
    renames = []
    rename = os.rename
    monkeypatch.setattr(render_module.os, "rename", lambda *args: (renames.append(args), rename(*args)))

    render_site(project / "blueprint", output, lean_root=project)

    assert renames == []


def test_render_fsyncs_the_new_site_and_its_parent(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    fsync = os.fsync
    synced: set[tuple[int, int]] = set()

    def record(descriptor: int) -> None:
        metadata = os.fstat(descriptor)
        synced.add((metadata.st_dev, metadata.st_ino))
        fsync(descriptor)

    monkeypatch.setattr(render_module.os, "fsync", record)
    _render(tmp_path)

    output = tmp_path / "out"
    published = [tmp_path, output, *output.rglob("*")]
    assert [path for path in published if (path.stat().st_dev, path.stat().st_ino) not in synced] == []


def test_published_modes_follow_the_umask(tmp_path: Path) -> None:
    project = _project(tmp_path)
    output = tmp_path / "out"
    previous = os.umask(0o027)
    try:
        render_site(project / "blueprint", output, lean_root=project)
    finally:
        os.umask(previous)

    published = [output, *output.rglob("*")]
    assert {stat.S_IMODE(path.stat().st_mode) for path in published if path.is_dir()} == {0o750}
    assert {stat.S_IMODE(path.stat().st_mode) for path in published if path.is_file()} == {0o640}


def test_metadata_only_changes_during_a_render_do_not_fail_it(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    project, output, _site = _published(tmp_path)
    render_pages = render_module._render_pages

    def touch(*args, **kwargs):
        report = render_pages(*args, **kwargs)
        for path in (output / "README.md", project / "blueprint/README.md", project / "Project/Basic.lean"):
            os.utime(path)
        return report

    monkeypatch.setattr(render_module, "_render_pages", touch)

    assert render_site(project / "blueprint", output, lean_root=project).warnings == []


def test_renders_into_sibling_outputs_wait_for_each_other_instead_of_failing(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    project = _project(tmp_path)
    barrier = threading.Barrier(2)
    locked_parent = site_output_module._locked_parent

    def together(parent: Path):
        barrier.wait(timeout=30)
        return locked_parent(parent)

    monkeypatch.setattr(site_output_module, "_locked_parent", together)
    outputs = [tmp_path / "public/a", tmp_path / "public/b"]
    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(lambda output: render_site(project / "blueprint", output, lean_root=project), outputs))

    assert all((output / PUBLICATION_MANIFEST).is_file() for output in outputs)
    assert not _debris(tmp_path / "public")


def test_a_commit_lock_held_past_the_deadline_names_the_parent(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    import fcntl

    project = _project(tmp_path)
    output = tmp_path / "out"
    monkeypatch.setattr(site_output_module, "_PUBLICATION_LOCK_WAIT_SECONDS", 0.2)
    holder = os.open(tmp_path, os.O_RDONLY)
    try:
        fcntl.flock(holder, fcntl.LOCK_EX)
        with pytest.raises(PublicationError, match="kept the output parent .* locked"):
            render_site(project / "blueprint", output, lean_root=project)
    finally:
        os.close(holder)

    assert not output.exists()
    assert not _debris(tmp_path)


@pytest.mark.skipif(
    not hasattr(os, "geteuid") or os.geteuid() == 0,
    reason="root ignores directory read permission",
)
def test_render_accepts_an_ancestor_that_grants_search_but_not_read(tmp_path: Path) -> None:
    home = tmp_path / "home"
    project = _project(home / "alice")
    output = project / "site-src"
    home.chmod(0o311)
    try:
        render_site(project / "blueprint", output, lean_root=project)
        render_site(project / "blueprint", output, lean_root=project)
    finally:
        home.chmod(0o755)

    assert json.loads((output / PUBLICATION_MANIFEST).read_text(encoding="utf-8"))["complete"]
    assert not _debris(project)


@pytest.mark.parametrize(
    ("name", "generated"),
    [
        ("Summary.md", "SUMMARY.md"),
        ("Dependencies.md", "dependencies.md"),
        ("Dependencies.json", "dependencies.json"),
        ("Structure.md", "structure.md"),
        ("Publication.json", PUBLICATION_MANIFEST),
        ("Assets/logo.svg", "assets"),
        ("Stylesheets/site.css", "stylesheets"),
        ("stylesheets/Blueprint.css", "stylesheets/blueprint.css"),
        ("assets/Autoform.svg", "assets/autoform.svg"),
        ("javascripts/Blueprint-dag.js", "javascripts/blueprint-dag.js"),
        ("Progress.md", None),
        ("roadmap/dependencies.md", None),
        ("roadmap/dependencies.json", None),
    ],
)
def test_only_names_that_collide_with_generated_output_are_refused(
    tmp_path: Path, name: str, generated: str | None
) -> None:
    project = _project(tmp_path)
    authored = project / "blueprint" / name
    authored.parent.mkdir(exist_ok=True)
    authored.write_text("# Authored\n", encoding="utf-8")
    output = tmp_path / "out"

    if generated is None:
        render_site(project / "blueprint", output, lean_root=project)
        assert (output / graph_pages.published_path(Path(name))).is_file()
        return
    with pytest.raises(PublicationError, match=f"only in case from the generated {re.escape(generated)}"):
        render_site(project / "blueprint", output, lean_root=project)
    assert not output.exists()


def test_output_must_have_an_ordinary_final_component(tmp_path: Path) -> None:
    project = _project(tmp_path)

    with pytest.raises(PublicationError, match="ordinary directory"):
        render_site(project / "blueprint", tmp_path / "child" / "..", lean_root=project)

    assert not (tmp_path / "child").exists()


def test_blueprint_paths_that_differ_only_in_case_are_refused(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    project = _project(tmp_path)
    bind = capture_module.bind_directory_tree

    @contextmanager
    def with_a_case_alias(*args, **kwargs):  # what a case-sensitive volume can hold
        with bind(*args, **kwargs) as tree:
            snapshot = tree.capture()
        files = (*snapshot.files, ("roadmap/TOP.md", b"# Top\n"))
        yield SimpleNamespace(capture=lambda: dataclasses.replace(snapshot, files=files))

    monkeypatch.setattr(capture_module, "bind_directory_tree", with_a_case_alias)

    with pytest.raises(PublicationError, match="roadmap/TOP.md and roadmap/top.md: they differ only in case"):
        render_site(project / "blueprint", tmp_path / "out", lean_root=project)
    assert not (tmp_path / "out").exists()


def test_lasting_capture_failures_name_their_cause(tmp_path: Path) -> None:
    project = _project(tmp_path)

    with pytest.raises(PublicationError, match="blueprint directory does not exist"):
        render_site(project / "bluepirnt", tmp_path / "out", lean_root=project)
    with pytest.raises(PublicationError, match="Lean root does not exist or is not a directory"):
        render_site(project / "blueprint", tmp_path / "out", lean_root=project / "nope")

    alias = project / "Project/Alias.lean"
    alias.symlink_to(project / "Project/Basic.lean")
    with pytest.raises(PublicationError, match="unsafe Lean source Project/Alias.lean: symbolic links"):
        render_site(project / "blueprint", tmp_path / "out", lean_root=project)
    alias.unlink()

    if hasattr(os, "geteuid") and os.geteuid() != 0:
        secret = project / "blueprint/roadmap/secret.md"
        secret.write_text("# Secret\n", encoding="utf-8")
        secret.chmod(0)
        try:
            with pytest.raises(PublicationError, match="permission denied: roadmap/secret.md"):
                render_site(project / "blueprint", tmp_path / "out", lean_root=project)
        finally:
            secret.unlink()

    os.mkfifo(project / "blueprint/roadmap/trap.md")
    with pytest.raises(PublicationError, match=r"trap\.md: named pipe"):
        render_site(project / "blueprint", tmp_path / "out", lean_root=project)
    assert not (tmp_path / "out").exists()


def test_a_blueprint_that_cannot_be_examined_is_not_called_missing(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    # From Python 3.14, is_dir() gives False for a path it cannot examine, which said the blueprint
    # did not exist. Before 3.14 it raised out of render with a traceback.
    project = _project(tmp_path)
    unexaminable(monkeypatch, project / "blueprint")

    with pytest.raises(PublicationError) as caught:
        render_site(project / "blueprint", tmp_path / "out", lean_root=project)

    (issue,) = caught.value.issues
    assert issue == (
        "blueprint could not be captured: directory tree cannot be inspected safely: "
        "permission denied while opening the directory root"
    )


def test_a_transient_lean_listing_change_is_retried(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    project = _project(tmp_path)
    open_sources = lean_module.open_project_sources
    calls = []

    def change_once(*args, **kwargs):
        calls.append(kwargs)
        if len(calls) == 1:
            raise TreeChangedError("directory tree changed while it was captured")
        return open_sources(*args, **kwargs)

    monkeypatch.setattr(lean_module, "open_project_sources", change_once)

    assert render_site(project / "blueprint", tmp_path / "out", lean_root=project).linked == 2
    assert len(calls) == 2
    assert calls[-1]["limits"].max_entries is None  # the Lean walk has no entry cap


def test_a_blueprint_that_changes_while_it_is_read_asks_for_a_retry(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    project = _project(tmp_path)

    def changing(*args, **kwargs):
        raise TreeChangedError("directory tree changed while it was captured")

    monkeypatch.setattr(capture_module, "bind_directory_tree", changing)

    with pytest.raises(PublicationError, match="blueprint changed while it was read; retry"):
        render_site(project / "blueprint", tmp_path / "out", lean_root=project)
    assert not (tmp_path / "out").exists()


def test_entries_added_removed_or_renamed_during_a_render_publish_the_captured_generation(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    project, output, previous = _published(tmp_path)
    blueprint = project / "blueprint"
    _edit(blueprint / "roadmap/top.md", "The main result.", "Revised.")
    undisturbed = tmp_path / "undisturbed"
    render_site(blueprint, undisturbed, lean_root=project)
    render_pages = render_module._render_pages

    def churn_then_render(*args, **kwargs):
        _edit(blueprint / "README.md", "# Overview", "# Edited mid-render")
        (blueprint / "roadmap/added.md").write_text("# Added\n\nSaved mid-render.\n", encoding="utf-8")
        (blueprint / "roadmap/base.md").unlink()
        (blueprint / "roadmap").rename(blueprint / "moved")
        return render_pages(*args, **kwargs)

    monkeypatch.setattr(render_module, "_render_pages", churn_then_render)
    render_site(blueprint, output, lean_root=project)

    # Render replaced the previous site with the generation it captured, byte for byte: the revised article,
    # the overview as it was, no added page, Base still published, and nothing under the new directory name.
    assert _tree(output) == _tree(undisturbed) != previous


def test_repository_links_use_the_verified_commit_not_a_mutable_ref(tmp_path: Path) -> None:
    project = _project(tmp_path)
    commit = _commit_project(project)
    output = tmp_path / "out"

    render_site(project / "blueprint", output, lean_root=project, repository_url=_REPOSITORY, ref="HEAD")

    assert json.loads((output / PUBLICATION_MANIFEST).read_text(encoding="utf-8"))["git_ref"] == commit
    assert f"/blob/{commit}/Project/Basic.lean#L5" in (output / "wiki/README.md").read_text(encoding="utf-8")


def test_a_symlinked_lean_root_still_gets_verified_links(tmp_path: Path) -> None:
    project = _project(tmp_path)
    commit = _commit_project(project)
    alias = tmp_path / "project-alias"
    alias.symlink_to(project, target_is_directory=True)
    output = tmp_path / "out"

    report = render_site(project / "blueprint", output, lean_root=alias, repository_url=_REPOSITORY, ref=commit)

    assert report.linked == 2
    assert f"/blob/{commit}/blueprint/roadmap/top.md" in (output / "wiki/README.md").read_text(encoding="utf-8")


def test_dirty_lean_snapshot_does_not_borrow_the_clean_commit_ref(tmp_path: Path) -> None:
    project = _project(tmp_path)
    commit = _commit_project(project)
    _edit(project / "Project/Basic.lean", "end Project", "end Project\n-- uncommitted")
    output = tmp_path / "out"

    report = render_site(project / "blueprint", output, lean_root=project, repository_url=_REPOSITORY, ref="HEAD")

    assert "/blob/" not in (output / "wiki/README.md").read_text(encoding="utf-8")
    assert json.loads((output / PUBLICATION_MANIFEST).read_text(encoding="utf-8"))["git_ref"] is None
    assert report.warnings == [
        "repository links were omitted because the captured Lean inputs do not match one "
        f"verified local Git commit: Project/Basic.lean differs from commit {commit[:12]}"
    ]


@pytest.mark.parametrize(
    "layout", ["beside", "inside", "implicit"], ids=["blueprint-beside-the-lean-root", "blueprint-inside-it", "no-lean-root"]
)
def test_a_lean_root_below_the_repository_top_level_gets_links_at_repository_paths(
    tmp_path: Path, layout: str
) -> None:
    repo = tmp_path / "repo"
    repo.mkdir()
    project = _with_source_notes(repo).rename(repo / "v1")
    (project / "blueprint/sources/scan.pdf").write_bytes(b"%PDF-1.4\n")
    _edit(project / "blueprint/roadmap/top.md", "The main result.", "The main result, from the [scan](../sources/scan.pdf).")
    # Beside the Lean root, at a path other than the copy's fallback name, blueprint/.
    if layout == "beside":
        (repo / "docs").mkdir()
        blueprint = (project / "blueprint").rename(repo / "docs" / "blueprint")
    else:
        blueprint = project / "blueprint"
    commit = _commit_project(repo)
    output = tmp_path / "out"

    # Without --lean-root the Lean root is the vault's parent, here v1/.
    lean_root = None if layout == "implicit" else project
    report = render_site(blueprint, output, lean_root=lean_root, repository_url=_REPOSITORY, ref="HEAD")

    chapter = (output / "wiki/README.md").read_text(encoding="utf-8")
    assert report.linked == 2
    assert report.warnings == []
    assert f"/blob/{commit}/v1/Project/Basic.lean#L5" in chapter
    vault = "docs/blueprint" if layout == "beside" else "v1/blueprint"
    assert f"/blob/{commit}/{vault}/roadmap/top.md" in chapter
    assert f"/blob/{commit}/{vault}/sources/scan.pdf" in chapter
    assert "](../sources/paper.md#lemma-3)" in chapter
    assert json.loads((output / PUBLICATION_MANIFEST).read_text(encoding="utf-8"))["git_ref"] == commit


@pytest.mark.parametrize("nested", [False, True], ids=["sibling", "nested-checkout"])
def test_a_blueprint_outside_the_repository_keeps_its_lean_code_links(tmp_path: Path, nested: bool) -> None:
    project = _project(tmp_path)
    if nested:  # a submodule or a separate clone inside the Lean repository
        subprocess.run(["git", "init", "-q"], cwd=project / "blueprint", check=True)
        _git_commit(project / "blueprint", "notes")
        blueprint = project / "blueprint"
    else:
        blueprint = (project / "blueprint").rename(tmp_path / "notes")
    commit = _commit_project(project)
    output = tmp_path / "out"

    report = render_site(blueprint, output, lean_root=project, repository_url=_REPOSITORY, ref="HEAD")

    chapter = (output / "wiki/README.md").read_text(encoding="utf-8")
    assert f"/blob/{commit}/Project/Basic.lean#L5" in chapter
    # Render's copy places the vault at blueprint/, which names nothing in the Lean repository's commit.
    assert f"/blob/{commit}/blueprint/" not in chapter
    assert json.loads((output / PUBLICATION_MANIFEST).read_text(encoding="utf-8"))["git_ref"] == commit
    assert report.warnings == []


def test_an_uncommitted_blueprint_edit_drops_only_the_markdown_source_links(tmp_path: Path) -> None:
    project = _project(tmp_path)
    commit = _commit_project(project)
    _edit(project / "blueprint/roadmap/top.md", "The main result.", "The main result, revised.")
    output = tmp_path / "out"

    report = render_site(project / "blueprint", output, lean_root=project, repository_url=_REPOSITORY, ref="HEAD")

    chapter = (output / "wiki/README.md").read_text(encoding="utf-8")
    assert f"/blob/{commit}/Project/Basic.lean#L5" in chapter
    assert f"/blob/{commit}/blueprint/" not in chapter
    assert json.loads((output / PUBLICATION_MANIFEST).read_text(encoding="utf-8"))["git_ref"] == commit
    assert report.warnings == [
        "Markdown source links were omitted because the captured blueprint does not match the verified "
        f"local Git commit: blueprint/roadmap/top.md differs from commit {commit[:12]}"
    ]


@pytest.mark.parametrize("note", ["untracked.md", ""])
def test_an_untracked_source_note_or_directory_gets_no_commit_link(tmp_path: Path, note: str) -> None:
    project = _project(tmp_path)
    _edit(project / "blueprint/roadmap/README.md", "# Roadmap", f"# Roadmap\n\nSee [sources](../sources/{note}).")
    commit = _commit_project(project)
    (project / "blueprint/sources").mkdir()
    if note:
        (project / "blueprint/sources" / note).write_text("# Local note\n", encoding="utf-8")
    output = tmp_path / "out"

    report = render_site(project / "blueprint", output, lean_root=project, repository_url=_REPOSITORY, ref=commit)

    assert f"/{commit}/blueprint/sources" not in (output / "wiki/README.md").read_text(encoding="utf-8")
    assert not note or (output / "sources" / note).is_file()
    # An empty folder holds nothing to link, so the commit need not hold it.
    omitted = [warning for warning in report.warnings if warning.startswith("Markdown source links were omitted")]
    assert len(omitted) == (1 if note else 0)


def test_markdown_source_permalink_quotes_the_original_repository_path(tmp_path: Path) -> None:
    project = _project(tmp_path)
    roadmap = project / "blueprint/roadmap"
    move_annotated(roadmap / "top.md", roadmap / "top lemma é.md")
    _edit(roadmap / "README.md", "(top.md)", "(top%20lemma%20%C3%A9.md)")
    commit = _commit_project(project)
    output = tmp_path / "out"

    render_site(project / "blueprint", output, lean_root=project, repository_url=_REPOSITORY)

    page = (output / "wiki/README.md").read_text(encoding="utf-8")
    assert f"/blob/{commit}/blueprint/roadmap/top%20lemma%20%C3%A9.md" in page
    assert ".autoform-publication" not in page and "autoform-blueprint-" not in page


def _print_composed_names(monkeypatch: pytest.MonkeyPatch) -> None:
    """Make `git ls-tree` and `git rev-parse` print e + U+0301 composed, as macOS Git does.

    Elsewhere Git keeps names as written.
    """
    run = subprocess.run

    def composed(command, *args, **kwargs):
        completed = run(command, *args, **kwargs)
        if "ls-tree" in command or ("rev-parse" in command and "--show-prefix" in command):
            completed.stdout = completed.stdout.replace("e\u0301".encode(), "\u00e9".encode())
        return completed

    monkeypatch.setattr(repository_module.subprocess, "run", composed)


def test_decomposed_file_names_link_to_the_spelling_git_committed(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    project = _project(tmp_path)
    roadmap = project / "blueprint/roadmap"
    # NFD é, as some Cocoa apps write it, and U+212B ANGSTROM SIGN, which NFC would replace but Git keeps.
    name = "Poincare\u0301\u212b"
    move_annotated(roadmap / "top.md", roadmap / f"{name}.md")
    (project / "Project/Basic.lean").rename(project / f"Project/{name}.lean")
    (project / "blueprint/sources").mkdir()
    (project / "blueprint/sources" / f"{name}.md").write_text("# Notes\n", encoding="utf-8")
    (project / "blueprint/sources" / f"{name}.pdf").write_bytes(b"%PDF-1.4\n")
    _edit(roadmap / "README.md", "(top.md)", f"({name}.md)")
    _edit(roadmap / "README.md", "# Roadmap", f"# Roadmap\n\nSee [notes](../sources/{name}.md) and [scan](../sources/{name}.pdf).")
    subprocess.run(["git", "init", "-q"], cwd=project, check=True)
    subprocess.run(["git", "config", "core.precomposeunicode", "true"], cwd=project, check=True)
    commit = _git_commit(project, "fixture")
    output = tmp_path / "out"
    _print_composed_names(monkeypatch)

    report = render_site(project / "blueprint", output, lean_root=project, repository_url=_REPOSITORY, ref=commit)

    chapter = (output / "wiki/README.md").read_text(encoding="utf-8")
    committed = "Poincar%C3%A9%E2%84%AB"
    assert f"/blob/{commit}/Project/{committed}.lean#L5" in chapter
    assert f"/blob/{commit}/blueprint/roadmap/{committed}.md" in chapter
    assert f"/blob/{commit}/blueprint/sources/{committed}.pdf" in chapter
    assert f"[notes](../sources/{name}.md)" in chapter and (output / "sources" / f"{name}.md").is_file()
    assert report.warnings == []


def test_a_decomposed_lean_root_below_the_top_level_links_the_spelling_git_committed(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    repo = tmp_path / "repo"
    repo.mkdir()
    # Spelled as stored, NFD, as `--lean-root .` gives it after `cd` into a folder Finder named.
    project = _project(repo).rename(repo / "Poincare\u0301")
    (project / "Project/Basic.lean").rename(project / "Project/Be\u0301.lean")
    subprocess.run(["git", "init", "-q"], cwd=repo, check=True)
    subprocess.run(["git", "config", "core.precomposeunicode", "true"], cwd=repo, check=True)
    commit = _git_commit(repo, "fixture")
    output = tmp_path / "out"
    _print_composed_names(monkeypatch)

    report = render_site(project / "blueprint", output, lean_root=project, repository_url=_REPOSITORY, ref=commit)

    chapter = (output / "wiki/README.md").read_text(encoding="utf-8")
    assert f"/blob/{commit}/Poincar%C3%A9/Project/B%C3%A9.lean#L5" in chapter
    assert f"/blob/{commit}/Poincar%C3%A9/blueprint/roadmap/top.md" in chapter
    assert report.warnings == []


def test_a_link_to_a_folder_names_the_spelling_git_committed(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    project = _project(tmp_path)
    blueprint = project / "Poincare\u0301" / "blueprint"  # a folder name decomposed on disk, as Finder writes it
    blueprint.parent.mkdir()
    (project / "blueprint").rename(blueprint)
    (blueprint / "sources").mkdir()
    (blueprint / "sources/paper.md").write_text("# Paper\n", encoding="utf-8")
    (blueprint / "sources/drafts").mkdir()
    (blueprint / "sources/drafts/.gitkeep").write_text("", encoding="utf-8")  # committed, but never captured
    _edit(
        blueprint / "roadmap/README.md",
        "# Roadmap",
        "# Roadmap\n\nSee [the notes](../sources/), [the paper](../sources/paper.md) and [drafts](../sources/drafts/).",
    )
    subprocess.run(["git", "init", "-q"], cwd=project, check=True)
    subprocess.run(["git", "config", "core.precomposeunicode", "true"], cwd=project, check=True)
    commit = _git_commit(project, "fixture")
    _print_composed_names(monkeypatch)

    report = render_site(blueprint, tmp_path / "out", lean_root=project, repository_url=_REPOSITORY, ref=commit)

    chapter = (tmp_path / "out/wiki/README.md").read_text(encoding="utf-8")
    assert f"/tree/{commit}/Poincar%C3%A9/blueprint/sources" in chapter
    assert "[the paper](../sources/paper.md)" in chapter
    assert f"/blob/{commit}/Poincar%C3%A9/blueprint/roadmap/top.md" in chapter
    assert f"/{commit}/Poincar%C3%A9/blueprint/sources/drafts" in chapter
    assert "Poincare%CC%81" not in chapter
    assert report.warnings == []


def test_links_into_the_blueprint_quote_the_ref_and_name_the_committed_spelling(tmp_path: Path) -> None:
    # A ref with a slash stays one path segment, and the path is the spelling Git committed.
    committed = "blueprint/sources/Poincar\u00e9\u212b.md"
    base = render_module._SourceBase(
        _REPOSITORY, "feature/topic", "blueprint/sources", {"blueprint/sources/Poincar\u00e9\u00c5.md": committed}
    )
    assert base.href(("Poincare\u0301\u212b.md",)) == (
        f"{_REPOSITORY}/blob/feature%2Ftopic/blueprint/sources/Poincar%C3%A9%E2%84%AB.md"
    )

    root = tmp_path.resolve()
    article = "blueprint/roadmap/Poincare\u0301\u212b.md"
    linker = SimpleNamespace(
        repository_url=_REPOSITORY,
        ref="feature/topic",
        links_blueprint=True,
        spellings={article: "blueprint/roadmap/Poincar\u00e9\u212b.md"},
    )
    node = SimpleNamespace(path=root / article, title="Poincar\u00e9")

    link = statement_box_module._vault_source_link(node, repo_root=root, linker=linker)

    assert f'href="{_REPOSITORY}/blob/feature%2Ftopic/blueprint/roadmap/Poincar%C3%A9%E2%84%AB.md"' in link


def test_in_repo_outputs_never_supply_lean_source_links(tmp_path: Path) -> None:
    project = _project(tmp_path)
    (project / "blueprint/proofs.lean").write_text("theorem BlueprintProof : True := trivial\n", encoding="utf-8")
    _edit(project / "blueprint/roadmap/top.md", "lean: Project.top", "lean: BlueprintProof")
    commit = _commit_project(project)

    for name in ("aaa-output", "zzz-output"):
        render_site(project / "blueprint", project / name, lean_root=project, repository_url=_REPOSITORY)
        page = (project / name / "wiki/README.md").read_text(encoding="utf-8")
        assert f"{_REPOSITORY}/blob/{commit}/blueprint/proofs.lean#L1" in page


@pytest.mark.parametrize("schema", ["autoform-publication/v1", "autoform-publication/v2"])
def test_an_older_site_in_the_lean_root_is_never_indexed(tmp_path: Path, schema: str) -> None:
    project = _project(tmp_path)
    (project / "blueprint/proofs.lean").write_text("theorem BlueprintProof : True := trivial\n", encoding="utf-8")
    _edit(project / "blueprint/roadmap/top.md", "lean: Project.top", "lean: BlueprintProof")
    commit = _commit_project(project)
    older = project / "aaa-output"
    render_site(project / "blueprint", older, lean_root=project, repository_url=_REPOSITORY)
    manifest = json.loads((older / PUBLICATION_MANIFEST).read_text(encoding="utf-8"))
    _manifest(older, json.dumps({**manifest, "schema": schema}))

    render_site(project / "blueprint", project / "zzz-output", lean_root=project, repository_url=_REPOSITORY)

    page = (project / "zzz-output/wiki/README.md").read_text(encoding="utf-8")
    assert f"{_REPOSITORY}/blob/{commit}/blueprint/proofs.lean#L1" in page


def test_audit_and_render_skip_a_site_and_its_mkdocs_copy_alike(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    project = _project(tmp_path)
    proofs = project / "blueprint/Proofs.lean"
    proofs.write_text("theorem BlueprintProof : True := trivial\n", encoding="utf-8")
    render_site(project / "blueprint", project / "site-src", lean_root=project)
    # What `mkdocs build` does with the template's docs_dir and site_dir.
    shutil.copytree(project / "site-src", project / "site")
    proofs.write_text("theorem RenamedProof : True := trivial\n", encoding="utf-8")
    render_site(project / "blueprint", project / "site-src", lean_root=project)
    rendered = json.loads((project / "site-src" / PUBLICATION_MANIFEST).read_text(encoding="utf-8"))
    audited: list[str] = []

    def snapshot_project_sources(root, **options):
        snapshot = lean_module.snapshot_project_sources(root, **options)
        audited.append(snapshot.revision)
        return snapshot

    monkeypatch.setattr(audit_module, "snapshot_project_sources", snapshot_project_sources)
    _edit(project / "blueprint/roadmap/top.md", "lean: Project.top", "lean: BlueprintProof")
    result = audit_blueprint(project / "blueprint", lean_root=project)

    assert audited == [rendered["lean_source_revision"]]
    assert ("lean-target-not-found", "Lean declaration target was not found: BlueprintProof") in {
        (finding.code, finding.reason) for finding in result.findings
    }


def test_a_capture_during_a_render_skips_the_stage_being_written(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    project = _project(tmp_path)
    (project / "blueprint/Proofs.lean").write_text("theorem BlueprintProof : True := trivial\n", encoding="utf-8")
    write_bytes = Path.write_bytes
    captured: list[list[str]] = []

    def write_then_capture(self: Path, data: bytes) -> int:
        # Render writes the site's copy of each file from the bytes it captured.
        result = write_bytes(self, data)
        if self.suffix == ".lean" and any(part.startswith(site_output_module._STAGE_PREFIX) for part in self.parts):
            snapshot = lean_module.snapshot_project_sources(project)
            captured.append(sorted(path.as_posix() for path, _data in snapshot.source_files))
        return result

    monkeypatch.setattr(Path, "write_bytes", write_then_capture)
    render_site(project / "blueprint", project / "site-src", lean_root=project)

    assert captured == [["Project/Basic.lean", "blueprint/Proofs.lean"]]


def test_a_capture_while_render_rewrites_its_manifest_skips_the_stage(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    project = _project(tmp_path)
    (project / "blueprint/Proofs.lean").write_text("theorem BlueprintProof : True := trivial\n", encoding="utf-8")
    write_bytes, replace = Path.write_bytes, os.replace
    captured: list[list[str]] = []

    def capture() -> None:
        snapshot = lean_module.snapshot_project_sources(project)
        captured.append(sorted(path.as_posix() for path, _data in snapshot.source_files))

    def truncate_capture_then_write(self: Path, data: bytes) -> int:
        if self.name == render_module.PUBLICATION_MANIFEST:
            open(self, "wb").close()  # where an in-place write leaves the file first
            capture()
        return write_bytes(self, data)

    def capture_around_replace(source, target, *args, **kwargs) -> None:
        manifest = Path(target).name == render_module.PUBLICATION_MANIFEST
        if manifest:
            capture()
        replace(source, target, *args, **kwargs)
        if manifest:
            capture()

    monkeypatch.setattr(Path, "write_bytes", truncate_capture_then_write)
    monkeypatch.setattr(render_module.os, "replace", capture_around_replace)
    render_site(project / "blueprint", project / "site-src", lean_root=project)

    assert captured
    assert all(files == ["Project/Basic.lean", "blueprint/Proofs.lean"] for files in captured), captured


def test_a_heading_shown_as_code_is_not_a_page_title() -> None:
    text = "```markdown\n# Not the title\n```\n\n# Title\n\nBody.\n"

    assert _first_h1(text) == "Title"
    assert _document_body(text).startswith("```markdown\n# Not the title\n```")


def test_a_fence_that_never_closes_does_not_hide_the_page_title() -> None:
    # The site and article_parts read a fence without a closing line as text.
    text = "Intro.\n\n```lean\n\n# Title\n\nBody.\n"

    assert _first_h1(text) == "Title"
    assert _document_body(text) == "Intro.\n\n```lean\n\n\nBody."
