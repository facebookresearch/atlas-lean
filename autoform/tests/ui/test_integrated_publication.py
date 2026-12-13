"""Full mathematical reading and graph navigation share canonical book routes."""

from __future__ import annotations

import json
import re
from pathlib import Path
from urllib.parse import unquote, urlsplit

import html5lib
import pytest
from mkdocs.utils.meta import get_data

from autoform_cli.graph import load_graph
from autoform_cli.markdown import header_title, site_converter
from autoform_cli.ui import dag_viewer, graph_pages, project_map, render, site_files
from tests.facts_fixture import write_annotated


def _decoded_relations(index: dict) -> list[list[object]]:
    """Read either supported endpoint form without changing IDs or typed counts."""
    identifiers = [node["id"] for node in index["nodes"]]
    known = set(identifiers)
    assert len(known) == len(identifiers) and all(type(name) is str for name in identifiers)
    rows = index.get("relations", [])
    assert type(rows) is list
    decoded = []
    for row in rows:
        assert type(row) is list and len(row) == 4
        endpoints = []
        for endpoint in row[:2]:
            if type(endpoint) is int:
                assert 0 <= endpoint < len(identifiers)
                name = identifiers[endpoint]
            else:
                assert type(endpoint) is str
                name = endpoint
            assert name in known
            endpoints.append(name)
        statement, proof = row[2:]
        assert type(statement) is int and type(proof) is int
        assert statement >= 0 and proof >= 0 and statement + proof > 0
        decoded.append([*endpoints, statement, proof])
    return decoded


def _write(path: Path, content: str) -> None:
    write_annotated(path, content)


def _project(tmp_path: Path, *, topic: str = "chapter", hidden: bool = False) -> tuple[Path, str, str]:
    project = tmp_path / "project"
    blueprint = project / "blueprint"
    _write(blueprint / "README.md", "# Overview\n\nOne mathematical library.\n\n- [Mathematics](roadmap/README.md)\n")
    _write(blueprint / "roadmap/README.md", f"# All mathematics\n\n- [Topic]({topic}/README.md)\n")
    _write(blueprint / "coverage/README.md", "# Coverage\n\n| Area | Coverage | Evidence |\n| --- | --- | --- |\n| Scope | MAPPED | Author review |\n")
    _write(blueprint / "roadmap" / topic / "README.md", (
        "---\narea: Analysis\nnavigation: module\n---\n\n# Operator theory\n\n"
        "This complete narrative introduces the operators and their notation.\n\n"
        "- [Statements](part-01/README.md)\n- [Mathematical note](note.md)\n"
    ))
    group = f"{topic}/part-01"
    _write(blueprint / "roadmap" / group / "README.md", (
        "---\nnavigation: transparent\n---\n\n# Operator statements\n\n"
        "The hypotheses are written before each conclusion.\n\n- [Base](base.md)\n- [Main theorem](main.md)\n"
    ))
    _write(blueprint / "roadmap" / group / "base.md", (
        "---\ndeclaration: def\nstatement: formalized\nlean: Demo.base\n---\n\n"
        "# Base\n\nThe base value is zero.\n\n## Depends on\n\nNo prerequisites.\n"
    ))
    explanation = "Every step in this mathematical explanation is recorded explicitly. " * 12
    _write(blueprint / "roadmap" / group / "main.md", (
        "---\ndeclaration: theorem\nstatement: formalized\nproof: formalized\nlean: Demo.main\n---\n\n"
        "# Main theorem\n\nThe proposition $0 = 0$ holds. " + explanation +
        "This final sentence must remain present in the reading view.\n\n"
        "## Proof notes\n\nThe proof uses reflexivity.\n\n## Depends on\n\n- [Base](base.md)\n"
    ))
    _write(blueprint / "roadmap" / topic / "note.md", (
        "# A mathematical note\n\nThis independent narrative remains a complete book page.\n"
    ))
    _write(project / "Demo.lean", "namespace Demo\ndef base : Nat := 0\ntheorem main : 0 = 0 := rfl\nend Demo\n")
    if hidden:
        _write(blueprint / "roadmap/private/README.md", "---\npublished: false\n---\n\n# Private plans\n")
        _write(blueprint / "roadmap/private/secret.md", "# PRIVATE_READING_MARKER\n\nPrivate mathematical notes.\n")
        _write(blueprint / "atlas.json", '{"schema":"autoform-atlas/v1","areas":{"Secret area":["private/secret"]}}')
    return project, group, explanation


def _tree(page: Path):
    body, _metadata = get_data(page.read_text(encoding="utf-8"))
    converter = site_converter()
    html = converter.convert(body)
    return html5lib.parse(html, treebuilder="etree", namespaceHTMLElements=False)


def _class(tree, name: str):
    return [element for element in tree.iter() if name in element.get("class", "").split()]


def test_complete_book_content_and_authoritative_cards_survive_without_javascript(tmp_path: Path) -> None:
    project, group, explanation = _project(tmp_path)
    blueprint, output = project / "blueprint", tmp_path / "out"
    before = {path.relative_to(blueprint): path.read_bytes() for path in blueprint.rglob("*.md")}

    render.render_site(blueprint, output, lean_root=project)

    for relative in ("README.md", "wiki/README.md", "wiki/chapter/README.md", "wiki/chapter/note.md", f"wiki/{group}/README.md"):
        tree = _tree(output / relative)
        assert len(_class(tree, "bp-explorer-page")) == 1
        (reading,) = _class(tree, "bp-reading-source")
        # The page's first-paint frame (dag_viewer.render_boot) shares the viewer's classes.
        frames = _class(tree, "bp-book-frame")
        (viewer,) = [element for element in _class(tree, "bp-dag-viewer") if element not in frames]
        assert reading.get("data-page-title")
        assert viewer.get("data-graph-src") and viewer.get("data-catalog-src") and viewer.get("data-page-href")
        assert viewer.get("data-scope-id")
    tree = _tree(output / "wiki" / group / "README.md")
    (reading,) = _class(tree, "bp-reading-source")
    text = "".join(reading.itertext())
    assert explanation.strip() in text
    assert "This final sentence must remain present in the reading view." in text
    assert "The proof uses reflexivity." in text
    assert len(text) > 420
    cards = _class(reading, "bp-thmwrapper")
    # Each card's anchor is on its heading, which search makes a record of.
    assert [(card.get("data-autoform-node-id"), _class(card, "bp-thmheading")[0].get("id")) for card in cards] == [
        (f"{group}/base", "base"), (f"{group}/main", "main"),
    ]
    assert not (output / "wiki" / group / "main.md").exists()
    assert not _class(tree, "bp-context-link")
    assert before == {path.relative_to(blueprint): path.read_bytes() for path in blueprint.rglob("*.md")}


def test_each_page_first_paints_the_books_frame_with_the_trail_its_first_commit_draws(tmp_path: Path) -> None:
    """Before the explorer starts, a page shows the book's frame with the trail, "← topic" line and Browse label the
    explorer's routeTrail, renderReaderContext and syncControls draw at its first commit, so nothing in the head moves
    when it takes over."""
    project, group, _explanation = _project(tmp_path)
    _write(project / "blueprint/roadmap/chapter/library/README.md", "---\nnavigation: source\n---\n\n# Library inventory\n")
    output = tmp_path / "out"

    render.render_site(project / "blueprint", output, lean_root=project)

    def first_paint(relative: str, depth: int):
        tree = _tree(output / relative)
        (frame,) = _class(tree, "bp-book-frame")
        assert frame.get("hidden") is not None and frame.get("data-search-exclude") is not None
        # The frame stands before the page's container. Both link the explorer's stylesheet: the frame's styles the first
        # paint, and the container's keeps the book styled once the explorer removes the frame.
        body = tree.find("body")
        assert [child.get("class") for child in body] == [frame.get("class"), "bp-explorer-page"]
        sheets = [link for link in tree.iter("link") if link.get("data-autoform-dag-style") is not None]
        assert [link.get("href") for link in sheets] == ["../" * depth + "stylesheets/blueprint-dag.css"] * 2
        assert sheets[0] in frame.iter("link") and sheets[1] in body[1].iter("link")
        # The script that moves the reading into the frame comes first in the reading, before anything it would show.
        (reading,) = _class(tree, "bp-reading-source")
        assert reading[0].tag == "script" and "<script>" + reading[0].text + "</script>" == dag_viewer.BOOT_SCRIPT
        assert not _class(frame, "bp-dag-stage") and _class(frame, "bp-reading-body")
        (crumbs,) = _class(frame, "bp-dag-breadcrumb")
        trail = [
            ("".join(item.itertext()), None if (link := item.find("a")) is None else link.get("href"),
             item.get("aria-current"))
            for item in crumbs.find("ol")
        ]
        lines = [
            ("".join(line.itertext()), line.find("a").get("href"), line.get("data-boot-target"))
            for line in _class(frame, "bp-reading-context")
        ]
        (browse,) = _class(frame, "bp-dag-browse")
        return trail, lines, "".join(browse.itertext())

    # Browse offers source texts where the page's topic holds a source track: the chapter's library, or anything in
    # the project on a page outside a topic.
    assert first_paint("README.md", 0) == ([("Home", None, "page")], [], "Browse")
    # A topic's page says which topic it is only while its address names one of its statements, as the book does.
    assert first_paint("wiki/README.md", 1) == (
        [("Home", "../index.html", None), ("All mathematics", None, "page")],
        [("← All mathematics", "index.html", "")], "Browse",
    )
    assert first_paint("wiki/chapter/README.md", 2) == (
        [("Home", "../../index.html", None), ("All mathematics", "../index.html", None),
         ("Operator theory", None, "page")],
        [("← Operator theory", "index.html", "")], "Browse",
    )
    # A page in a topic links its topic in the trail and above its reading.
    assert first_paint("wiki/chapter/note.md", 2) == (
        [
            ("Home", "../../index.html", None), ("All mathematics", "../index.html", None),
            ("Operator theory", "index.html", None), ("A mathematical note", None, "page"),
        ],
        [("← Operator theory", "index.html", None)], "Browse",
    )
    # A transparent group stands for its topic in the trail, as the book's trail flattens it.
    assert first_paint(f"wiki/{group}/README.md", 3) == (
        [("Home", "../../../index.html", None), ("All mathematics", "../../index.html", None),
         ("Operator theory", "../index.html", None)],
        [("← Operator statements", "index.html", "")], "Statements",
    )
    # A title is typeset where the book's reading label typesets it, and shown as typed otherwise.
    assert render._label_html("Operators on $L^2$") == 'Operators on <span class="arithmatex">\\(L^2\\)</span>'
    assert render._label_html("A < B and `code`") == "A &lt; B and `code`"


def test_a_pages_frame_holds_the_trail_of_each_statement_address_and_the_marks_its_first_commit_reads(
    tmp_path: Path,
) -> None:
    """A page with statement cards carries the trail the book's routeTrail draws on an address naming one of them,
    which the boot script swaps in, and every page marks what the book's first commit reads from the search index:
    whether the page's place is a topic, and which cards are results. No result owns a page."""
    project, group, _explanation = _project(tmp_path)
    _write(project / "blueprint/roadmap/chapter/library/README.md", (
        "---\nnavigation: source\n---\n\n# Library inventory\n\n- [Inspected module](module.md)\n"
    ))
    _write(project / "blueprint/roadmap/chapter/library/module.md", (
        "---\ncatalog: module\n---\n\n# Inspected module\n\nThis module inventory is not a mathematical proof.\n"
    ))
    output = tmp_path / "out"

    render.render_site(project / "blueprint", output, lean_root=project)

    def statements(relative: str):
        (crumbs,) = _class(_tree(output / relative), "bp-dag-breadcrumb")
        template = crumbs.find("template")
        return None if template is None else [
            ("".join(item.itertext()), None if (link := item.find("a")) is None else link.get("href"),
             item.get("aria-current"), item.get("data-anchor"))
            for item in template
        ]

    # A transparent group's statements: Home and the topics, as on the page, then the statement's title.
    assert statements(f"wiki/{group}/README.md") == [
        ("Home", "../../../index.html", None, None), ("All mathematics", "../../index.html", None, None),
        ("Operator theory", "../index.html", None, None),
        ("Base", None, "page", "base"), ("Main theorem", None, "page", "main"),
    ]
    # A statement on its topic's own page links that topic too, as the book does once the address names it.
    assert statements("wiki/chapter/library/README.md") == [
        ("Home", "../../../index.html", None, None), ("All mathematics", "../../index.html", None, None),
        ("Operator theory", "../index.html", None, None), ("Library inventory", "index.html", None, None),
        ("Inspected module", None, "page", "module"),
    ]
    assert statements("wiki/chapter/README.md") is None and statements("wiki/chapter/note.md") is None

    index = json.loads((output / graph_pages.SEARCH_INDEX).read_text(encoding="utf-8"))
    records = {record["id"]: record for record in index["nodes"]}
    topics, results = {}, {}
    for page in output.rglob("*.md"):
        tree = _tree(page)
        readings = _class(tree, "bp-reading-source")
        if not readings:
            continue
        (reading,) = readings
        owner = reading.get("data-autoform-node-id")
        assert owner is None or records[owner]["result"] is False, page
        topics[page.relative_to(output).as_posix()] = reading.get("data-autoform-topic") is not None
        results.update(
            (card.get("data-autoform-node-id"), card.get("data-autoform-result") is not None)
            for card in _class(tree, "bp-thmwrapper")
        )
    # A topic is its own scope, and neither a source track nor a module's inventory. A page with no node of its own,
    # Home or the coverage page, has the roadmap for its place.
    assert {page: topic for page, topic in topics.items() if not page.startswith("dependencies/")} == {
        "README.md": True, "coverage/README.md": True, "wiki/README.md": True, "wiki/chapter/README.md": True,
        f"wiki/{group}/README.md": True, "wiki/chapter/note.md": False,
        "wiki/chapter/library/README.md": False,
    }
    assert results == {node_id: records[node_id]["result"] for node_id in results}
    assert results == {f"{group}/base": True, f"{group}/main": True, "chapter/library/module": False}


def test_each_pages_map_path_leads_where_the_maps_first_view_lands(tmp_path: Path) -> None:
    """A book page carries the map's chain of parts down to the part the map's first view opens for it, which the map
    otherwise finds through its search file: the page's place when the map has it, else the nearest part above a
    place the map flattens or leaves out. Each row names the file that holds it, each part is a child of the part
    before it, and the page's result cards sit in the last one. The roadmap opens the whole project and gets none.
    The WebKit tests check that the map's first view lands where the path ends."""
    project, group, _explanation = _project(tmp_path)
    blueprint = project / "blueprint"
    # A second chapter in the first one's area and a third in another make a region; a module topic inside the
    # chapter makes a deeper part; a source track that holds no results is left off the map.
    _write(blueprint / "roadmap/chapter/advanced/README.md", "---\nnavigation: module\n---\n\n# Advanced operators\n")
    for node_id, area in (("second", "Analysis"), ("third", "Algebra")):
        _write(blueprint / f"roadmap/{node_id}/README.md", f"---\narea: {area}\nnavigation: module\n---\n\n# {node_id.title()}\n")
    for node_id, name in (("chapter/advanced/bound", "bound"), ("second/lemma", "second"), ("third/lemma", "third")):
        _write(blueprint / f"roadmap/{node_id}.md", (
            f"---\ndeclaration: theorem\nstatement: formalized\nlean: Demo.{name}\n---\n\n# Result {name}\n\n"
            "The proposition $1 = 1$ holds.\n\n## Depends on\n\nNo prerequisites.\n"
        ))
    _write(blueprint / "roadmap/chapter/library/README.md", "---\nnavigation: source\n---\n\n# Library inventory\n\n- [Inspected module](module.md)\n")
    _write(blueprint / "roadmap/chapter/library/module.md", "---\ncatalog: module\n---\n\n# Inspected module\n\nAn inventory.\n")
    _write(project / "Demo.lean", (
        "namespace Demo\ndef base : Nat := 0\ntheorem main : 0 = 0 := rfl\ntheorem bound : 1 = 1 := rfl\n"
        "theorem second : 1 = 1 := rfl\ntheorem third : 1 = 1 := rfl\nend Demo\n"
    ))
    output = tmp_path / "out"

    render.render_site(blueprint, output, lean_root=project)

    data = output / project_map.MAP_DIRECTORY
    index = json.loads((data / "index.json").read_text(encoding="utf-8"))
    search = json.loads((data / "search.json").read_text(encoding="utf-8"))
    parts = search["parts"]
    position = {row[0]: at for at, row in enumerate(parts)}
    homes = {
        rest[0] if isinstance(rest, list) else parts[at][0] + "/" + rest: parts[at][0]
        for _title, _lean, at, rest in search["rows"]
    }

    paths = {}
    for page in output.rglob("*.md"):
        tree = _tree(page)
        readings = _class(tree, "bp-reading-source")
        if not readings:
            continue
        (reading,) = readings
        frames = _class(tree, "bp-book-frame")
        (viewer,) = [element for element in _class(tree, "bp-dag-viewer") if element not in frames]
        relative = page.relative_to(output).as_posix()
        if viewer.get("data-map-path") is None:
            assert viewer.get("data-map-path-for") is None, relative
            continue
        rows = json.loads(viewer.get("data-map-path"))
        # The map starts where the book points it on an address naming no statement: the page's own node, or its scope.
        start = reading.get("data-autoform-node-id") or viewer.get("data-scope-id")
        assert viewer.get("data-map-path-for") == start, relative
        assert [row[1] for row in rows] == [parts[position[part]][2] for part, _file in rows], relative
        assert rows[0][0] in {region["id"] for region in index["regions"]}, relative
        for (above, above_file), (part, _file) in zip(rows, rows[1:]):
            shard = json.loads((data / "parts" / above_file).read_text(encoding="utf-8"))
            assert part in {child["id"] for child in shard["parts"][above]["children"]}, (relative, part)
        for card in _class(tree, "bp-thmwrapper"):
            if card.get("data-autoform-result") is not None:
                assert homes[card.get("data-autoform-node-id")] == rows[-1][0], (relative, card.get("data-autoform-node-id"))
        paths[relative] = [part for part, _file in rows]
    region = "region:Analysis"
    # Every other page, the home page and the roadmap's among them, opens the whole project and carries no path.
    assert {page: parts for page, parts in paths.items() if not page.startswith("dependencies/")} == {
        "wiki/chapter/README.md": [region, "chapter"], f"wiki/{group}/README.md": [region, "chapter"],
        "wiki/chapter/note.md": [region, "chapter"], "wiki/chapter/library/README.md": [region, "chapter"],
        "wiki/chapter/advanced/README.md": [region, "chapter", "chapter/advanced"],
        "wiki/second/README.md": [region, "second"], "wiki/third/README.md": ["third"],
    }


def test_book_pages_ask_early_for_the_maps_script_style_and_index(tmp_path: Path) -> None:
    """Beside the explorer's stylesheet, and so outside the first paint's frame, a book page asks at low priority for
    the files the map needs once the book's first commit starts it, as the book and the map later ask for them."""
    project, group, _explanation = _project(tmp_path)
    output = tmp_path / "out"

    render.render_site(project / "blueprint", output, lean_root=project)

    for relative, depth in (("README.md", 0), (f"wiki/{group}/README.md", 3)):
        tree = _tree(output / relative)
        (frame,) = _class(tree, "bp-book-frame")
        early = [link for link in tree.iter("link") if link.get("rel") == "preload"]
        assert [(link.get("href"), link.get("as"), link.get("crossorigin"), link.get("fetchpriority")) for link in early] == [
            ("../" * depth + "javascripts/project-map.js", "script", None, "low"),
            ("../" * depth + "stylesheets/project-map.css", "style", None, "low"),
            # The map reads its data with fetch(), a CORS request even on the same origin.
            ("../" * depth + "dependencies/map/data/index.json", "fetch", "", "low"),
        ]
        container = tree.find("body")[1]
        assert all(link in container.iter("link") and link not in frame.iter("link") for link in early)
        assert all(((output / relative).parent / link.get("href")).resolve().is_file() for link in early), relative


def test_routes_preserve_encoded_book_anchors_and_real_scope_metadata(tmp_path: Path) -> None:
    topic = "Analysis % café"
    project, group, _explanation = _project(tmp_path, topic=topic)
    output = tmp_path / "out"

    render.render_site(project / "blueprint", output, lean_root=project)

    index_path = output / graph_pages.SEARCH_INDEX
    index = json.loads(index_path.read_text(encoding="utf-8"))
    records = {record["id"]: record for record in index["nodes"]}
    theorem = records[f"{group}/main"]
    assert theorem["result"] is True and records[f"{group}/base"]["result"] is True
    assert theorem["route"] == "../wiki/Analysis%20%25%20caf%C3%A9/part-01/index.html#main"
    assert "url" not in theorem and "data_url" not in theorem  # The route and the page's own graph cover both.
    assert records[group]["data_url"] == "scopes/Analysis%20%25%20caf%C3%A9/part-01.json"
    assert theorem["scope"] == group and type(theorem["parent"]) is int
    assert index["nodes"][theorem["parent"]]["id"] == group
    assert "area" not in theorem  # No area guessed from the directory name.
    assert records[topic]["scope"] == topic and records[topic]["area"] == "Analysis"
    assert records[topic]["navigation"] == "module"
    assert records[group]["scope"] == group and records[group]["navigation"] == "transparent"
    assert all(records[node_id]["result"] is False for node_id in ("roadmap", topic, group, f"{topic}/note"))
    assert _decoded_relations(index) == [[f"{group}/base", f"{group}/main", 1, 0]]
    for record in records.values():
        assert ("data_url" in record) == (record["kind"] == "scope")
        if record["kind"] == "scope":
            assert (index_path.parent / unquote(record["data_url"])).resolve().is_file()
    alias = html5lib.parse((output / "dependencies/scopes" / f"{group}.html").read_text(encoding="utf-8"),
                           treebuilder="etree", namespaceHTMLElements=False)
    (viewer,) = _class(alias, "bp-dag-viewer")
    assert viewer.get("data-page-href") == "../../../wiki/Analysis%20%25%20caf%C3%A9/part-01/index.html"
    assert "This final sentence" not in "".join(alias.itertext())
    assert urlsplit(theorem["route"]).fragment == "main"


def test_emitted_result_flags_use_declarations_not_progress_or_lean_availability(tmp_path: Path) -> None:
    project, group, _explanation = _project(tmp_path)
    blueprint, output = project / "blueprint", tmp_path / "out"
    root = blueprint / "roadmap/README.md"
    _write(root, "---\ndeclaration: def\n---\n\n" + root.read_text(encoding="utf-8"))
    chapter = blueprint / "roadmap" / group
    _write(chapter / "ready.md", "---\ndeclaration: def\n---\n\n# Ready definition\n\nA concrete definition, not yet in Lean.\n")
    _write(chapter / "planned.md", (
        "---\ndeclaration: theorem\n---\n\n# Planned theorem\n\nA concrete theorem with an unstated prerequisite.\n\n"
        "## Depends on\n\n- [Ready definition](ready.md)\n"
    ))
    _write(chapter / "deferred.md", "---\nnot_ready: true\n---\n\n# Deferred scope\n\nNo concrete declaration has been chosen.\n")
    _write(chapter / "source.md", "---\nnavigation: source\n---\n\n# Original textbook\n\nThis page records provenance.\n")
    _write(blueprint / "sources/ledger.md", "# Declaration ledger\n\nThe existing module declarations.\n")
    ledger = "\n## Sources\n\n- [Declaration ledger](../../../sources/ledger.md)\n"
    _write(chapter / "pending.md", "---\ncatalog: module\n---\n\n# Pending inventory\n" + ledger)
    _write(chapter / "checked.md", (
        "---\ncatalog: module\nlean: Demo.main\nstatement: formalized\nproof: formalized\n---\n\n# Checked inventory\n" + ledger
    ))
    coverage = blueprint / "coverage/README.md"
    _write(coverage, coverage.read_text(encoding="utf-8") + (
        f"| Existing modules | INVENTORIED | [Pending](../roadmap/{group}/pending.md), [Checked](../roadmap/{group}/checked.md) |\n"
    ))

    render.render_site(blueprint, output, lean_root=project)

    index = json.loads((output / graph_pages.SEARCH_INDEX).read_text(encoding="utf-8"))
    records = {record["id"]: record for record in index["nodes"]}
    for name, expected_status in (("ready", "can_state"), ("planned", "planned")):
        record = records[f"{group}/{name}"]
        assert record["status"] == expected_status and "lean" not in record
        assert record["result"] is True
    for name, expected_status in (("pending", "inventory_pending"), ("checked", "inventory_checked")):
        record = records[f"{group}/{name}"]
        assert record["status"] == expected_status and record["result"] is False
        assert record["catalog"] == "module"
    assert all("catalog" not in records[node_id] for node_id in ("roadmap", "chapter/note", f"{group}/ready", f"{group}/main"))
    graph = load_graph(blueprint)
    assert graph.nodes["roadmap"].formalizable  # A declared container is still organization, not a leaf result.
    assert records["roadmap"]["result"] is False
    for node_id in ("chapter", group, "chapter/note", f"{group}/deferred", f"{group}/source"):
        assert records[node_id]["result"] is False
    assert records[f"{group}/main"]["result"] is True
    assert all(type(record["result"]) is bool for record in records.values())


def test_emitted_result_ids_and_book_anchors_preserve_reserved_looking_prefixes(tmp_path: Path) -> None:
    project, _group, _explanation = _project(tmp_path)
    blueprint, output = project / "blueprint", tmp_path / "out"
    ids = ("Geometry", "scope:Geometry", "boundary:Geometry")
    for node_id in ids:
        _write(blueprint / "roadmap" / f"{node_id}.md", (
            f"---\ndeclaration: theorem\n---\n\n# Exact {node_id}\n\nThe distinct statement belonging to {node_id}.\n"
        ))

    render.render_site(blueprint, output, lean_root=project)

    index = json.loads((output / graph_pages.SEARCH_INDEX).read_text(encoding="utf-8"))
    records = {record["id"]: record for record in index["nodes"]}
    chapter = _tree(output / "wiki/README.md")
    cards = {card.get("data-autoform-node-id"): card for card in _class(chapter, "bp-thmwrapper")}
    assert len({records[node_id]["route"] for node_id in ids}) == len(ids)
    for node_id in ids:
        record, card = records[node_id], cards[node_id]
        assert record["id"] == node_id and record["result"] is True
        assert record["route"] == "../wiki/index.html#" + _class(card, "bp-thmheading")[0].get("id")
        assert record["scope"] == "roadmap" and type(record["parent"]) is int
        assert index["nodes"][record["parent"]]["id"] == "roadmap"
        assert "url" not in record
        assert f"The distinct statement belonging to {node_id}." in "".join(card.itertext())


def test_shared_style_is_planned_written_and_not_duplicated_in_pages(tmp_path: Path) -> None:
    project, group, _explanation = _project(tmp_path)
    output = tmp_path / "out"

    render.render_site(project / "blueprint", output, lean_root=project)

    graph = load_graph(project / "blueprint")
    assert dag_viewer.STYLE_PATH in site_files._site_paths(graph)
    style = output / dag_viewer.STYLE_PATH
    assert style.read_text(encoding="utf-8") == dag_viewer._style()
    manifest = json.loads((output / render.PUBLICATION_MANIFEST).read_text(encoding="utf-8"))
    assert dag_viewer.STYLE_PATH in manifest["files"]
    page = output / "wiki" / group / "README.md"
    assert '<style data-autoform-dag-style>' not in page.read_text(encoding="utf-8")
    links = [element for element in _tree(page).iter("link") if element.get("data-autoform-dag-style") is not None]
    # The first paint's frame links the stylesheet, and so does the container that outlasts it.
    assert len(links) == 2
    # An old dependency page only redirects, so it loads no stylesheet.
    assert "data-autoform-dag-style" not in (output / "dependencies.html").read_text(encoding="utf-8")
    summary = (output / "SUMMARY.md").read_text(encoding="utf-8")
    assert "- Mathematics" in summary and "- Graph" not in summary
    assert "Dependency explorer" not in summary


def test_legacy_aliases_keep_exact_canonical_links_in_a_strict_mkdocs_build(tmp_path: Path) -> None:
    mkdocs_build = pytest.importorskip("mkdocs.commands.build")
    from mkdocs.config import load_config

    project, group, _explanation = _project(tmp_path)
    # Links to the old generated pages name Markdown no longer published; they go where their stubs send readers.
    note = project / "blueprint/roadmap/chapter/note.md"
    _write(note, note.read_text(encoding="utf-8") + (
        "\nSee the [dependency view](../../dependencies.md), the [explorer](../../dependencies/full.md#node=chapter) "
        "and the [structure](../../structure.md).\n"
    ))
    output, built = tmp_path / "out", tmp_path / "site"
    render.render_site(project / "blueprint", output, lean_root=project)
    config = tmp_path / "mkdocs.yml"
    _write(config, (
        f'site_name: Strict canonical publication\ndocs_dir: "{output}"\nsite_dir: "{built}"\n'
        'use_directory_urls: false\nstrict: true\nmarkdown_extensions:\n  - md_in_html\n'
    ))

    # Strict doc-link validation must accept every alias: the published HTML
    # route is not a missing Markdown source file. Do not suppress warnings.
    mkdocs_build.build(load_config(config_file=str(config)))

    published = (output / "wiki/chapter/note.md").read_text(encoding="utf-8")
    assert "[dependency view](../README.md)" in published and "[structure](../README.md)" in published
    assert "[explorer](../README.md#node=chapter)" in published
    for relative, href in (
        ("dependencies.html", "wiki/index.html"),
        (f"dependencies/scopes/{group}.html", "../../../wiki/chapter/part-01/index.html"),
        ("structure.html", "wiki/index.html"),
        ("roadmap/index.html", "../wiki/index.html"),
        (f"roadmap/{group}/index.html", "../../../wiki/chapter/part-01/index.html"),
        ("roadmap/chapter/note.html", "../../wiki/chapter/note.html"),
    ):
        tree = html5lib.parse((built / relative).read_text(encoding="utf-8"), treebuilder="etree", namespaceHTMLElements=False)
        (viewer,) = _class(tree, "bp-dag-viewer")
        assert viewer.get("data-page-href") == href and viewer.get("data-graph-src") is None
        assert [link.get("href") for link in tree.iter("a")] == [href]
        assert [link.get("href") for link in tree.iter("link") if link.get("rel") == "canonical"] == [href]
        # The site check reads only the link, so the script and the refresh are checked against it here.
        (script,) = [element for element in tree.iter("script") if "location.replace(" in (element.text or "")]
        assert json.loads(re.search(r'new URL\(("[^"]*"),location\.href\)', script.text)[1]) == href
        (refresh,) = [element for element in tree.iter("meta") if element.get("http-equiv") == "refresh"]
        assert refresh.get("content") == f"0; url={href}"
        assert (built / relative).parent.joinpath(href).resolve().is_file()
    assert not (built / "dependencies/full.json").exists()
    # MkDocs copies the stubs as they are: they stay out of site search.
    search = (built / "search/search_index.json").read_text(encoding="utf-8")
    assert "has moved" not in search and "Moved:" not in search


def test_unpublished_reading_and_route_data_never_enter_the_site(tmp_path: Path) -> None:
    project, _group, _explanation = _project(tmp_path, hidden=True)
    output = tmp_path / "out"

    render.render_site(project / "blueprint", output, lean_root=project)

    assert not (output / "wiki/private").exists()
    assert not (output / "atlas.json").exists()
    index = json.loads((output / graph_pages.SEARCH_INDEX).read_text(encoding="utf-8"))
    assert not any(record["id"].startswith("private") for record in index["nodes"])
    assert "Secret area" not in json.dumps(index)
    for page in (output / "wiki").rglob("*.md"):
        assert "PRIVATE_READING_MARKER" not in page.read_text(encoding="utf-8")


def test_typed_page_keeps_its_true_title_and_complete_reading_source(tmp_path: Path) -> None:
    page = tmp_path / "roadmap/note.md"
    full = "---\n" + header_title("Full source title") + "\n---\n\n<pre>All original source remains as typed.</pre>\n"
    framed = render._integrated_page(
        full, page=page, destination=tmp_path, payload=tmp_path / "dependencies.json",
        scope="roadmap", owner="note",
    )
    _write(page, framed)

    tree = _tree(page)
    (reading,) = _class(tree, "bp-reading-source")
    assert reading.get("data-page-title") == "Full source title"
    assert reading.get("data-autoform-node-id") == "note"
    assert "All original source remains as typed." in "".join(reading.itertext())
    assert not list(reading.iter("h1"))  # The client has the true title without inventing one from code.
    # The no-JavaScript fallback offers no link back to this page, and it and
    # the loading line stay out of search.
    (fallback,) = _class(tree, "bp-dag-fallback")
    assert "data-search-exclude" in fallback.attrib
    (loading,) = _class(tree, "bp-dag-loading")
    assert "data-search-exclude" in loading.attrib
    assert not _class(fallback, "bp-dag-fallback-list")
    assert all(link.get("href") != "#" for link in fallback.iter("a"))
