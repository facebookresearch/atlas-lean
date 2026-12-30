from __future__ import annotations

import json
from pathlib import Path

import pytest

from autoform_cli.graph import load_graph
from autoform_cli.status import derive
from autoform_cli.ui.graph_views import full_view
from autoform_cli.ui.render import render_site
from tests.facts_fixture import write_annotated
from tests.ui.test_render import _decoded_relations


def _render(blueprint: Path, output: Path) -> None:
    coverage = blueprint / "coverage/README.md"
    coverage.parent.mkdir(exist_ok=True)
    coverage.write_text(
        "# Coverage\n\n| Area | Coverage | Evidence |\n| --- | --- | --- |\n"
        "| Project scope | MAPPED | Source audit pending |\n",
        encoding="utf-8",
    )
    render_site(blueprint, output)


@pytest.mark.parametrize("root_depends_on_chapter", (False, True))
def test_render_publishes_dependencies_between_the_roadmap_root_and_a_chapter(
    tmp_path: Path,
    root_depends_on_chapter: bool,
) -> None:
    blueprint = tmp_path / "blueprint"
    roadmap = blueprint / "roadmap"
    chapter = roadmap / "chapter"
    chapter.mkdir(parents=True)
    (blueprint / "README.md").write_text(
        "# Book\n\n- [Roadmap](roadmap/README.md)\n- [Chapter](roadmap/chapter/README.md)\n",
        encoding="utf-8",
    )
    root_dependency = "\n## Depends on\n\n- [Chapter result](chapter/result.md)\n" if root_depends_on_chapter else ""
    (roadmap / "README.md").write_text(
        "# Root result\n" + root_dependency,
        encoding="utf-8",
    )
    chapter_dependency = "" if root_depends_on_chapter else "\n## Depends on\n\n- [Root result](../README.md)\n"
    (chapter / "README.md").write_text(
        "# Chapter\n\n- [Chapter result](result.md)\n",
        encoding="utf-8",
    )
    write_annotated(
        chapter / "result.md",
        "---\ndeclaration: theorem\n---\n\n# Chapter result\n" + chapter_dependency,
    )

    output = tmp_path / "site-src"
    _render(blueprint, output)

    search_index = json.loads((output / "dependencies/index.json").read_text(encoding="utf-8"))
    assert {node["title"] for node in search_index["nodes"]} == {
        "Root result",
        "Chapter",
        "Chapter result",
    }
    leaf = "chapter/result"
    assert _decoded_relations(search_index) == [[leaf, "roadmap", 1, 0] if root_depends_on_chapter else ["roadmap", leaf, 1, 0]]
    records = {node["id"]: node for node in search_index["nodes"]}
    assert records[leaf]["route"] == "../roadmap/chapter/index.html#result"
    assert records[leaf]["result"] is True and records["roadmap"]["result"] is False


def test_the_catalog_routes_the_root_to_the_page_that_drew_its_articles(tmp_path: Path) -> None:
    """The root's own articles were drawn on the book's top page, so the catalog routes the root there."""
    blueprint = tmp_path / "blueprint"
    roadmap = blueprint / "roadmap"
    section = roadmap / "chapter/section"
    section.mkdir(parents=True)
    (blueprint / "README.md").write_text("# Book\n\n- [Roadmap](roadmap/README.md)\n", encoding="utf-8")
    write_annotated(
        roadmap / "README.md",
        "---\narea: Analysis\n---\n\n# Roadmap\n\nThe whole project.\n\n"
        "- [Base](base.md)\n- [Chapter](chapter/README.md)\n",
    )
    write_annotated(roadmap / "base.md", "---\ndeclaration: def\n---\n\n# Base\n")
    write_annotated(
        roadmap / "chapter/README.md",
        "---\narea: Algebra\n---\n\n# Chapter\n\nChapter prose.\n\n"
        "- [Result](result.md)\n- [Section](section/README.md)\n",
    )
    (section / "README.md").write_text("# Section\n\n- [Deep](deep.md)\n", encoding="utf-8")
    for page, base in ((roadmap / "chapter/result.md", "../base.md"), (section / "deep.md", "../../base.md")):
        write_annotated(
            page,
            f"---\ndeclaration: theorem\n---\n\n# {page.stem.title()}\n\n## Depends on\n\n- [Base]({base})\n",
        )
    output = tmp_path / "site-src"

    _render(blueprint, output)

    records = {node["id"]: node for node in json.loads((output / "dependencies/index.json").read_text(encoding="utf-8"))["nodes"]}
    assert records["roadmap"]["route"] == "../roadmap/index.html"


def test_project_scopes_count_targets_not_notes(tmp_path: Path) -> None:
    blueprint = tmp_path / "blueprint"
    roadmap = blueprint / "roadmap"
    chapter = roadmap / "chapter"
    pair = roadmap / "pair"
    notes = roadmap / "notes"
    for directory in (chapter, pair, notes):
        directory.mkdir(parents=True)
    (blueprint / "README.md").write_text("# Book\n\n- [Chapter](roadmap/chapter/README.md)\n", encoding="utf-8")
    (roadmap / "README.md").write_text(
        "# Roadmap\n\n- [Chapter](chapter/README.md)\n- [Pair](pair/README.md)\n- [Notes](notes/README.md)\n",
        encoding="utf-8",
    )
    (chapter / "README.md").write_text("# Chapter\n\n- [Result](result.md)\n- [Note](note.md)\n", encoding="utf-8")
    write_annotated(
        chapter / "result.md",
        "---\ndeclaration: theorem\n---\n\n# Result\n\nStatement.\n\n## Depends on\n\nNo prerequisites.\n",
    )
    # The note declares nothing, so it is not a formalization target.
    (chapter / "note.md").write_text("# Note\n\nProse only.\n", encoding="utf-8")
    (pair / "README.md").write_text("# Pair\n\n- [First](first.md)\n- [Later](later.md)\n", encoding="utf-8")
    write_annotated(
        pair / "first.md",
        "---\ndeclaration: theorem\n---\n\n# First\n\nStatement.\n\n## Depends on\n\nNo prerequisites.\n",
    )
    # A leaf marked not ready declares nothing yet, but it is still a target.
    write_annotated(pair / "later.md", "---\nnot_ready: true\n---\n\n# Later\n\nDeferred.\n")
    (notes / "README.md").write_text("# Notes\n\n- [Aside](aside.md)\n", encoding="utf-8")
    (notes / "aside.md").write_text("# Aside\n\nProse only.\n", encoding="utf-8")

    output = tmp_path / "site-src"
    _render(blueprint, output)

    graph = load_graph(blueprint)
    scopes = {"chapter", "pair", "notes"}
    counts = {node.id: (node.item_count, node.status_counts) for node in full_view(graph, derive(graph)).nodes
              if node.id in scopes}
    assert counts == {
        "chapter": (1, (("can_state", 1),)),
        "pair": (2, (("can_state", 1), ("not_ready", 1))),
        "notes": (0, ()),
    }
    assert sum(count for count, _states in counts.values()) == 3
    index = json.loads((output / "dependencies/index.json").read_text(encoding="utf-8"))
    records = {node["id"]: node for node in index["nodes"]}
    assert records["chapter/note"]["result"] is False
    assert records["notes/aside"]["result"] is False and records["pair/later"]["result"] is False
    assert records["chapter/result"]["result"] is True and records["pair/first"]["result"] is True


def test_scope_counts_leave_out_containers(tmp_path: Path) -> None:
    blueprint = tmp_path / "blueprint"
    roadmap = blueprint / "roadmap"
    chapter = roadmap / "chapter"
    chapter.mkdir(parents=True)
    (blueprint / "README.md").write_text("# Book\n\n- [Chapter](roadmap/chapter/README.md)\n", encoding="utf-8")
    (roadmap / "README.md").write_text("# Roadmap\n\n- [Chapter](chapter/README.md)\n", encoding="utf-8")
    (chapter / "README.md").write_text("# Chapter\n\n- [Result](result.md)\n", encoding="utf-8")
    write_annotated(
        chapter / "result.md",
        "---\ndeclaration: theorem\n---\n\n# Result\n\nStatement.\n\n## Depends on\n\nNo prerequisites.\n",
    )

    # Scope counts include only the theorem, not the chapter that holds it.
    graph = load_graph(blueprint)
    scopes = {node.id: (node.item_count, node.status_counts) for node in full_view(graph, derive(graph)).nodes
              if node.kind == "scope"}
    assert scopes == {"roadmap": (1, (("can_state", 1),)), "chapter": (1, (("can_state", 1),))}
