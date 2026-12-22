"""`move`: an article renamed with every link and annotation that names it by its path, read back the same, or
nothing moved."""

from __future__ import annotations

import errno
import gzip
import io
import json
import os
import stat
from collections.abc import Callable
from datetime import datetime, timedelta, timezone
from pathlib import Path

import pytest

from autoform_cli import annotation_writer as writer
from autoform_cli import move
from autoform_cli.__main__ import main
from autoform_cli.annotations import read_links
from autoform_cli.article_identity import _proposed_id
from autoform_cli.graph import GraphValidationError, load_graph
from autoform_cli.move import MoveError, apply_move, plan_move
from autoform_cli.readback import load_readbacks
from tests.facts_fixture import write_annotated
from tests.unexaminable import unexaminable
from tests.test_markdown import ATLAS_FORMULA
from tests.write_faults import Faults

RENAME = "rename it (in Git: git mv through a temporary name)"
CANNOT_NAME = "a path holding '#', '?', ':', '|' or '\\'"
APPROVED = "---\nreview_approved: sha256:" + "0" * 64 + "\n---\n\n"
DRIFTS = "its review approval drifts, since this rewrites a link in its title or statement or moves the source passage"
VAULT = {
    "roadmap/README.md": "# Roadmap\n\n- [Chapter](chapter/README.md)\n",
    "roadmap/chapter/README.md": "# Chapter\n\nIntroduction.\n\n- [Lemma](lemma.md)\n- [Result](result.md)\n",
    "roadmap/chapter/lemma.md": "# Lemma\n\nA lemma.\n",
    "roadmap/chapter/result.md": (
        "# Result\n\nA result, by [the lemma](lemma.md#statement).\n\n## Depends on\n\n- [Lemma](lemma.md)\n\n"
        "## Sources\n\n- [Notes](../../sources/notes.md)\n"
    ),
    "sources/notes.md": (
        "# Notes\n\nSee [the result](../roadmap/chapter/result.md) and [the lemma][l].\n\n"
        "[l]: ../roadmap/chapter/lemma.md\n"
    ),
}
OTHER = {"roadmap/other/README.md": "# Other\n\nMore.\n"}


def _vault(tmp_path: Path, extra: dict[str, str] | None = None, annotated: tuple[str, ...] = ()) -> Path:
    """VAULT's files and *extra*'s, each page named in *annotated* with its facts in an annotation."""
    blueprint = tmp_path / "blueprint"
    for name, text in {**VAULT, **(extra or {})}.items():
        path = blueprint / name
        if name in annotated:
            write_annotated(path, text)
            continue
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")
    return blueprint


def _bytes(blueprint: Path) -> dict[str, bytes]:
    files = (path for path in blueprint.rglob("*") if path.is_file())
    return {path.relative_to(blueprint).as_posix(): path.read_bytes() for path in files}


def _plan(blueprint: Path, old: str, new: str, **options: str) -> move.MovePlan:
    # No claims file unless a test names one, so that no test reads the network.
    return plan_move(blueprint, str(blueprint / old), str(blueprint / new), **{"claims": None, **options})


def _move(blueprint: Path, old: str, new: str, **options: str) -> move.MovePlan:
    plan = _plan(blueprint, old, new, **options)
    apply_move(plan)
    return plan


def _refused(blueprint: Path, old: str, new: str, **options: str) -> list[str]:
    with pytest.raises(MoveError) as refused:
        _plan(blueprint, old, new, **options)
    return list(refused.value.issues)


def _undone(plan: move.MovePlan) -> list[str]:
    with pytest.raises(MoveError) as undone:
        apply_move(plan)
    return list(undone.value.issues)


def _migrated(blueprint: Path, *articles: str) -> None:
    """Give *blueprint* the writer's template and an annotation for each of *articles*: its frontmatter's facts, an
    article ID and ``origin: cited``, which leave the page."""
    (blueprint / "links/roadmap").mkdir(parents=True, exist_ok=True)
    (blueprint / "links/roadmap/_defaults.json").write_bytes(writer.dumps(writer.PROJECT_TEMPLATE))
    nodes = {node.path: node for node in load_graph(blueprint).nodes.values()}
    for article in articles:
        page = blueprint / article
        node = nodes[page.resolve()]
        content = page.read_bytes()
        facts = {**writer.frontmatter_facts(node.id, content.decode("utf-8")), "origin": "cited"}
        # The ID migrate would give an article that has none.
        facts.setdefault("article_id", _proposed_id(node.id, node.source_sha256))
        for path, data in writer.encode(blueprint, page, facts).items():
            if data is None:
                path.unlink(missing_ok=True)
            else:
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(data)
        page.write_bytes(writer.strip_facts(content))


def _mode(path: Path) -> int:
    return stat.S_IMODE(path.stat().st_mode)


def test_a_moved_article_takes_every_link_to_it_along(tmp_path: Path) -> None:
    blueprint = _vault(tmp_path, OTHER)

    plan = _plan(blueprint, "roadmap/chapter/lemma.md", "roadmap/other/basic-lemma.md")
    moved = apply_move(plan)

    assert set(moved.written) == {"roadmap/other/basic-lemma.md", *plan.edited}
    assert moved.removed == ("roadmap/chapter/lemma.md",)
    assert plan.top == ("chapter/lemma", "other/basic-lemma")
    assert plan.renamed == (("roadmap/chapter/lemma.md", "roadmap/other/basic-lemma.md"),)
    assert plan.edited == ("roadmap/chapter/README.md", "roadmap/chapter/result.md", "sources/notes.md")
    assert plan.claims == "not checked"
    assert "the site publishes what this moves at new addresses, and nothing redirects the old ones" in plan.warnings
    files = _bytes(blueprint)
    assert "roadmap/chapter/lemma.md" not in files
    assert files["roadmap/other/basic-lemma.md"] == b"# Lemma\n\nA lemma.\n"
    result = files["roadmap/chapter/result.md"].decode()
    assert "[the lemma](../other/basic-lemma.md#statement)" in result
    assert "- [Lemma](../other/basic-lemma.md)\n" in result
    assert "[l]: ../roadmap/other/basic-lemma.md\n" in files["sources/notes.md"].decode()
    graph = load_graph(blueprint)
    assert graph.nodes["chapter/result"].dependencies == ("other/basic-lemma",)


def test_a_moved_article_rebases_its_own_links(tmp_path: Path) -> None:
    blueprint = _vault(tmp_path, {"roadmap/chapter/part/README.md": "# Part\n\nA part.\n"})

    _move(blueprint, "roadmap/chapter/result.md", "roadmap/chapter/part/result.md")

    files = _bytes(blueprint)
    moved = files["roadmap/chapter/part/result.md"].decode()
    assert "[the lemma](../lemma.md#statement)" in moved
    assert "- [Lemma](../lemma.md)\n" in moved
    assert "- [Notes](../../../sources/notes.md)\n" in moved
    assert "[the result](../roadmap/chapter/part/result.md)" in files["sources/notes.md"].decode()
    assert load_graph(blueprint).nodes["chapter/part/result"].sources == ("../../../sources/notes.md",)


def test_a_new_destination_is_spelled_as_the_old_one_was(tmp_path: Path) -> None:
    use = "# Use\n\nA use.\n\n## Depends on\n\n- [Lemma](lemm%61.md)\n"
    blueprint = _vault(tmp_path, {"roadmap/chapter/use.md": use})

    _move(blueprint, "roadmap/chapter/lemma.md", "roadmap/chapter/lemma,2.md")

    # A destination written percent-encoded is written so again; any other only where Markdown needs it.
    assert (blueprint / "roadmap/chapter/use.md").read_text(encoding="utf-8") == use.replace("lemm%61", "lemma%2C2")
    assert "- [Lemma](lemma,2.md)\n" in (blueprint / "roadmap/chapter/README.md").read_text(encoding="utf-8")
    assert load_graph(blueprint).nodes["chapter/use"].dependencies == ("chapter/lemma,2",)


@pytest.mark.parametrize(("folder", "encoded"), [("C#", "C%23"), ("a|b", "a%7Cb")], ids=["hash", "pipe"])
def test_a_rebased_link_encodes_what_would_cut_it_in_a_folders_name(tmp_path: Path, folder: str, encoded: str) -> None:
    # Out of the folder, the lemma's link to the result there would otherwise name '../C' with a fragment after it, or
    # end a table's cell at the '|'.
    extra = {
        "roadmap/README.md": VAULT["roadmap/README.md"] + f"- [Folder]({encoded}/README.md)\n",
        f"roadmap/{folder}/README.md": "# Folder\n\nA folder.\n\n- [Lemma](lemma.md)\n- [Result](result.md)\n",
        f"roadmap/{folder}/lemma.md": "# Lemma\n\nA lemma, before [the result](result.md).\n",
        f"roadmap/{folder}/result.md": "# Result\n\nA result.\n",
    }
    blueprint = _vault(tmp_path, {**extra, **OTHER})

    _move(blueprint, f"roadmap/{folder}/lemma.md", "roadmap/other/lemma.md")

    moved = (blueprint / "roadmap/other/lemma.md").read_text(encoding="utf-8")
    assert moved == f"# Lemma\n\nA lemma, before [the result](../{encoded}/result.md).\n"


def test_a_moved_articles_escaped_link_is_rebased(tmp_path: Path) -> None:
    # Markdown reads 'lecture\_notes.md' as 'lecture_notes.md', so that is the file the link names from the new folder.
    extra = {
        "sources/lecture_notes.md": "# Lecture notes\n",
        "roadmap/chapter/part/README.md": "# Part\n\nA part.\n",
        "roadmap/chapter/result.md": (
            "# Result\n\nA result.\n\n## Sources\n\n- [Notes](../../sources/lecture\\_notes.md)\n"
        ),
    }
    blueprint = _vault(tmp_path, extra)

    _move(blueprint, "roadmap/chapter/result.md", "roadmap/chapter/part/result.md")

    moved = (blueprint / "roadmap/chapter/part/result.md").read_text(encoding="utf-8")
    assert "- [Notes](../../../sources/lecture_notes.md)\n" in moved


def test_a_folder_article_moves_with_its_folder_and_annotations(tmp_path: Path) -> None:
    extra = {
        "roadmap/chapter/figure.png": "not really a picture",
        "roadmap/chapter/.draft": "hidden, and carried",
        "roadmap/chapter/plot.py": "print('plot')\n",
        "roadmap/chapter/section/README.md": "# Section\n\nBy [the lemma](../lemma.md).\n\n- [Item](item.md)\n",
        "roadmap/chapter/section/item.md": "# Item\n\nAn item.\n",
        "roadmap/chapter/README.md": VAULT["roadmap/chapter/README.md"] + "- [Section](section/README.md)\n",
    }
    blueprint = _vault(tmp_path, extra)
    (blueprint / "roadmap/chapter/plot.py").chmod(0o755)
    (blueprint / "roadmap/chapter/empty").mkdir()
    _migrated(blueprint, "roadmap/chapter/result.md", "roadmap/chapter/README.md")
    (blueprint / "links/roadmap/chapter/notes.txt").write_text("not an annotation\n", encoding="utf-8")
    (blueprint / "links/roadmap/chapter/.keep").write_text("", encoding="utf-8")

    plan = _move(blueprint, "roadmap/chapter/README.md", "roadmap/part/README.md")

    assert plan.top == ("chapter", "part")
    assert dict(plan.ids) == {
        "chapter": "part",
        "chapter/lemma": "part/lemma",
        "chapter/result": "part/result",
        "chapter/section": "part/section",
        "chapter/section/item": "part/section/item",
    }
    files = _bytes(blueprint)
    assert not [name for name in files if name.startswith(("roadmap/chapter/", "links/roadmap/chapter/"))]
    assert files["roadmap/part/figure.png"] == b"not really a picture"
    assert files["roadmap/part/.draft"] == b"hidden, and carried"
    assert files["links/roadmap/part/notes.txt"] == b"not an annotation\n"
    assert "links/roadmap/part/.keep" in files
    assert _mode(blueprint / "roadmap/part/plot.py") == 0o755
    assert "- [Chapter](part/README.md)\n" in files["roadmap/README.md"].decode()
    assert "By [the lemma](../lemma.md)." in files["roadmap/part/section/README.md"].decode()
    assert "../../../roadmap/part/result.md" in files["links/roadmap/part/result.jsonl"].decode()
    graph = load_graph(blueprint)
    assert set(graph.nodes) == {"roadmap", *plan.ids.values()}
    assert graph.nodes["part/result"].origin == "cited"
    after = read_links(blueprint, {node.path: node.id for node in graph.nodes.values()})
    assert after is not None
    assert after.files[blueprint / "roadmap/part/result.md"] == ("links/roadmap/part/result.jsonl",)
    # Its folders go, the empty one included.
    assert not (blueprint / "roadmap/chapter").exists()
    assert not (blueprint / "links/roadmap/chapter").exists()


def test_an_undone_move_keeps_each_files_mode(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    blueprint = _vault(tmp_path, {"roadmap/chapter/plot.py": "print('plot')\n"})
    (blueprint / "roadmap/chapter/plot.py").chmod(0o755)
    before = _bytes(blueprint)
    plan = _plan(blueprint, "roadmap/chapter/README.md", "roadmap/part/README.md")
    Faults(monkeypatch).at("move read-back", returns=["part: reads back otherwise"])

    assert _undone(plan) == ["part: reads back otherwise", "nothing moved"]

    assert _bytes(blueprint) == before
    assert _mode(blueprint / "roadmap/chapter/plot.py") == 0o755


def test_a_moved_articles_annotations_move_with_it(tmp_path: Path) -> None:
    blueprint = _vault(tmp_path, OTHER)
    _migrated(blueprint, "roadmap/chapter/lemma.md")
    page = blueprint / "roadmap/chapter/lemma.md"
    mathlib = writer.annotation_paths(blueprint, page).mathlib
    mathlib.parent.mkdir(parents=True)
    (blueprint / "links/mathlib/_defaults.json").write_bytes(writer.dumps(writer.MATHLIB_TEMPLATE))
    row = {"subject": writer._subject(page, mathlib), "object": [{"location": {"declaration": "Nat.succ_le"}}]}
    mathlib.write_bytes(writer.dumps(row))
    assert load_graph(blueprint).nodes["chapter/lemma"].mathlib_declaration == "Nat.succ_le"
    old = (blueprint / "links/roadmap/chapter/lemma.jsonl").read_text(encoding="utf-8")
    old_mathlib = mathlib.read_text(encoding="utf-8")

    plan = _move(blueprint, "roadmap/chapter/lemma.md", "roadmap/other/lemma.md")

    assert ("links/roadmap/chapter/lemma.jsonl", "links/roadmap/other/lemma.jsonl") in plan.renamed
    assert ("links/mathlib/roadmap/chapter/lemma.jsonl", "links/mathlib/roadmap/other/lemma.jsonl") in plan.renamed
    # Only the reference changes; every other byte of the row stays.
    new = (blueprint / "links/roadmap/other/lemma.jsonl").read_text(encoding="utf-8")
    assert new == old.replace("roadmap/chapter/lemma.md", "roadmap/other/lemma.md")
    new_mathlib = (blueprint / "links/mathlib/roadmap/other/lemma.jsonl").read_text(encoding="utf-8")
    assert new_mathlib == old_mathlib.replace("roadmap/chapter/lemma.md", "roadmap/other/lemma.md")
    lemma = load_graph(blueprint).nodes["other/lemma"]
    assert (lemma.origin, lemma.mathlib_declaration) == ("cited", "Nat.succ_le")
    assert not (blueprint / "links/roadmap/chapter").exists()


def test_an_annotation_file_never_read_moves_as_it_is(tmp_path: Path) -> None:
    # Read as no article's annotation before, it need not be read as one after.
    blueprint = _vault(tmp_path, OTHER)
    (blueprint / "links/roadmap/chapter").mkdir(parents=True)
    (blueprint / "links/roadmap/chapter/lemma.jsonl").write_text("not an annotation\n", encoding="utf-8")

    _move(blueprint, "roadmap/chapter/lemma.md", "roadmap/other/lemma.md")

    assert (blueprint / "links/roadmap/other/lemma.jsonl").read_text(encoding="utf-8") == "not an annotation\n"


def test_a_reference_in_a_file_the_move_does_not_own_is_rewritten_alone(tmp_path: Path) -> None:
    blueprint = _vault(tmp_path, OTHER)
    row = {"subject": [{"type": "generic", "uri": "../roadmap/chapter/lemma.md"}], "note": "kept as written"}
    absolute = {"subject": [{"type": "generic", "uri": str(blueprint / "roadmap/chapter/lemma.md")}]}
    rows = ["  " + json.dumps(row), json.dumps(absolute)]
    (blueprint / "links").mkdir()
    (blueprint / "links/hand.jsonl").write_bytes("".join(f"{row}\r\n" for row in rows).encode())

    plan = _move(blueprint, "roadmap/chapter/lemma.md", "roadmap/other/lemma.md")

    assert "links/hand.jsonl" in plan.edited
    # A relative reference stays relative, and an absolute one absolute.
    expected = "".join(f"{row.replace('chapter/lemma.md', 'other/lemma.md')}\r\n" for row in rows)
    assert (blueprint / "links/hand.jsonl").read_bytes() == expected.encode()


def test_a_moved_annotation_file_rebases_every_reference(tmp_path: Path) -> None:
    blueprint = _vault(tmp_path, {"roadmap/part/README.md": "# Part\n\nA part.\n"})
    row = {
        "$schema": "../../schema.json",
        "subject": [
            {"type": "generic", "uri": "../../../roadmap/chapter/lemma.md", "location": {"profile": "../p.json"}},
            # A file beside it moves with it, so the reference stays.
            {"type": "generic", "uri": "../../../roadmap/chapter/result.md", "location": {"profile": "p.txt"}},
        ],
        "object": {"type": "generic", "uri": "../../../sources/notes.md"},
        "citation": {"uri": "../kept.md"},
    }
    (blueprint / "links/roadmap/chapter").mkdir(parents=True)
    (blueprint / "links/roadmap/chapter/hand.jsonl").write_text(json.dumps(row) + "\n", encoding="utf-8")
    (blueprint / "links/roadmap/chapter/p.txt").write_text("a profile\n", encoding="utf-8")

    _move(blueprint, "roadmap/chapter/README.md", "roadmap/part/chapter/README.md")

    moved = json.loads((blueprint / "links/roadmap/part/chapter/hand.jsonl").read_text(encoding="utf-8"))
    lemma, result = "../../../../roadmap/part/chapter/lemma.md", "../../../../roadmap/part/chapter/result.md"
    assert moved == {
        "$schema": "../../../schema.json",
        "subject": [
            {"type": "generic", "uri": lemma, "location": {"profile": "../../p.json"}},
            {"type": "generic", "uri": result, "location": {"profile": "p.txt"}},
        ],
        "object": {"type": "generic", "uri": "../../../../sources/notes.md"},
        "citation": {"uri": "../kept.md"},
    }
    assert (blueprint / "links/roadmap/part/chapter/p.txt").read_text(encoding="utf-8") == "a profile\n"


def test_a_rebased_reference_to_a_folder_keeps_its_slash(tmp_path: Path) -> None:
    blueprint = _vault(tmp_path, {"roadmap/part/README.md": "# Part\n\nA part.\n"})
    row = {**CITING_BESIDE, "object": {"type": "generic", "uri": "../../../sources/"}}
    (blueprint / "links/roadmap/chapter").mkdir(parents=True)
    (blueprint / "links/roadmap/chapter/hand.jsonl").write_text(json.dumps(row) + "\n", encoding="utf-8")

    _move(blueprint, "roadmap/chapter/README.md", "roadmap/part/chapter/README.md")

    moved = json.loads((blueprint / "links/roadmap/part/chapter/hand.jsonl").read_text(encoding="utf-8"))
    assert moved["object"]["uri"] == "../../../../sources/"


def test_what_literature_links_does_not_read_as_a_reference_is_left(tmp_path: Path) -> None:
    # Rows literature-links cannot read, which the loader leaves out, and an extension's own member keep every byte.
    rows = [
        '{"subject": [{"type": "generic", "uri": "../roadmap/chapter/lemma.md"}],}',
        '{"subject": [{"type": "generic", "uri": "../roadmap/chapter/lemma.md#\\udce9"}]}',
        '{"subject": [], "extensions": {"x": {"uri": "../roadmap/chapter/lemma.md"}}}',
        '{"subject": {"type": "generic", "uri": "../roadmap/chapter/lemma.md"}}',
    ]
    blueprint = _vault(tmp_path, OTHER)
    (blueprint / "links").mkdir()
    (blueprint / "links/hand.jsonl").write_text("\n".join(rows) + "\n", encoding="utf-8")

    _move(blueprint, "roadmap/chapter/lemma.md", "roadmap/other/lemma.md")

    moved = [*rows[:3], rows[3].replace("chapter/lemma.md", "other/lemma.md")]
    assert (blueprint / "links/hand.jsonl").read_text(encoding="utf-8") == "\n".join(moved) + "\n"


@pytest.mark.parametrize(
    ("old", "new", "issue"),
    [
        ("roadmap/chapter/lemma.md", "roadmap/chapter/result.md", "roadmap/chapter/result.md: exists"),
        ("roadmap/chapter/lemma.md", "roadmap/chapter/lemma.md", "the article is there already"),
        ("roadmap/chapter/lemma.md", "roadmap/chapter/Lemma.md", f"only in case; {RENAME}"),
        ("roadmap/chapter/lemma.md", "roadmap/chapter/.lemma.md", "a hidden path"),
        ("roadmap/chapter/lemma.md", "roadmap/chapter/a=b.md", "a path holding '='"),
        ("roadmap/chapter/lemma.md", "roadmap/chapter/lemma#2.md", CANNOT_NAME),
        ("roadmap/chapter/lemma.md", "roadmap/chapter/lemma?.md", CANNOT_NAME),
        ("roadmap/chapter/lemma.md", "roadmap/chapter/lemma:2.md", CANNOT_NAME),
        ("roadmap/chapter/lemma.md", "roadmap/chapter/le|mma.md", CANNOT_NAME),
        ("roadmap/chapter/lemma.md", "roadmap/chapter/le\\mma.md", CANNOT_NAME),
        ("roadmap/chapter/lemma.md", "roadmap/chapter/le\udce9mma.md", "not UTF-8, which a link names a file in"),
        ("roadmap/chapter/lemma.md", "roadmap/chapter/le\u0301mma.md", "not composed (NFC) as Git records it"),
        ("roadmap/chapter/lemma.md", "roadmap/Chapter/l.md", "roadmap/Chapter differs only in case from chapter"),
        ("roadmap/chapter/README.md", "roadmap/Chapter/inner/README.md", "differs only in case from chapter"),
        ("roadmap/chapter/lemma.md", "roadmap/loose/lemma.md", "roadmap/loose has no README.md"),
        ("roadmap/chapter/README.md", "roadmap/top/part/README.md", "roadmap/top has no README.md"),
        ("roadmap/chapter/lemma.md", "roadmap/chapter/lemma.MD", "not a Markdown path"),
        ("roadmap/chapter/lemma.md", "sources/lemma.md", "not a Markdown path"),
        ("roadmap/chapter/lemma.md", "roadmap/chapter/other/README.md", "a folder article moves as"),
        ("roadmap/chapter/README.md", "roadmap/chapter.md", "a folder article moves as"),
        ("roadmap/chapter/README.md", "roadmap/chapter/inner/README.md", "inside the folder that moves"),
        ("roadmap/README.md", "roadmap/top/README.md", "the roadmap's own README stays"),
        ("roadmap/chapter/lemma.md", "roadmap/roadmap.md", "is the roadmap's own README's"),
        ("roadmap/chapter/lemma.md", "roadmap/chapter.md", "roadmap/chapter/README.md has its node ID"),
        ("roadmap/chapter/lemma.md", "roadmap/af_0123456789abcdef01234567.md", "the form of an article ID"),
    ],
)
def test_a_move_no_blueprint_could_take_is_refused(tmp_path: Path, old: str, new: str, issue: str) -> None:
    blueprint = _vault(tmp_path)
    before = _bytes(blueprint)

    issues = _refused(blueprint, old, new)

    assert any(issue in found for found in issues), issues
    assert _bytes(blueprint) == before


@pytest.mark.parametrize(
    ("old", "new", "linked"),
    [
        ("roadmap/chapter/lemma.md", "roadmap/other/lemma.md", "links/roadmap/chapter/lemma.jsonl"),
        ("roadmap/chapter/README.md", "roadmap/part/README.md", "links/roadmap/chapter"),
    ],
)
def test_annotations_behind_a_symbolic_link_refuse_the_move(tmp_path: Path, old: str, new: str, linked: str) -> None:
    # The loader never follows the link, so nothing behind it is the article's to carry.
    blueprint = _vault(tmp_path, OTHER)
    shared = tmp_path / "shared"
    shared.mkdir()
    (shared / "lemma.jsonl").write_text("{}\n", encoding="utf-8")
    (blueprint / "links/roadmap").mkdir(parents=True)
    (blueprint / "links/roadmap/chapter").symlink_to(shared, target_is_directory=True)

    issues = _refused(blueprint, old, new)

    assert f"{linked}: reached through a symbolic link, which a move does not follow" in issues
    assert [path.name for path in shared.iterdir()] == ["lemma.jsonl"]


def test_a_link_the_new_name_would_break_refuses_the_move(tmp_path: Path) -> None:
    # The backtick in the new name would pair with the one after the link, and the link would read as code.
    blueprint = _vault(tmp_path, {"roadmap/chapter/use.md": "# Use\n\nSee [the lemma](lemma.md) and `code`.\n"})
    before = _bytes(blueprint)

    assert _refused(blueprint, "roadmap/chapter/lemma.md", "roadmap/chapter/le`mma.md") == [
        "roadmap/chapter/use.md:3: a link to lemma.md cannot be rewritten in place; edit it by hand first"
    ]
    assert _bytes(blueprint) == before


def test_a_link_the_site_reads_past_its_first_parenthesis_refuses_the_move(tmp_path: Path) -> None:
    # The graph's readers end the destination at its first ')', the site at the one that balances the '(', so no new
    # destination keeps both reading the book.
    page = "# Result\n\nA result.\n\n## Sources\n\n- [The book](../../sources/Book_(2001).md)\n"
    extra = {"sources/Book_(2001).md": "# Book\n", "roadmap/chapter/part/README.md": "# Part\n\nA part.\n"}
    blueprint = _vault(tmp_path, {**extra, "roadmap/chapter/result.md": page})
    before = _bytes(blueprint)

    issues = _refused(blueprint, "roadmap/chapter/result.md", "roadmap/chapter/part/result.md")

    stale = "a link to ../../sources/Book_(2001 cannot be rewritten in place; edit it by hand first"
    assert issues == [f"roadmap/chapter/result.md:7: {stale}"]
    assert _bytes(blueprint) == before


def test_a_link_no_reader_counts_is_named_and_left(tmp_path: Path) -> None:
    extra = {"roadmap/chapter/notes.md": "# Notes\n\nShown as code: `[Lemma](lemma.md)`.\n\n![Figure](lemma.md)\n"}
    blueprint = _vault(tmp_path, {**extra, **OTHER})

    plan = _move(blueprint, "roadmap/chapter/lemma.md", "roadmap/other/lemma.md")

    left = [warning for warning in plan.warnings if warning.startswith("roadmap/chapter/notes.md:")]
    assert [warning.split(":")[1] for warning in left] == ["3", "5"]
    assert (blueprint / "roadmap/chapter/notes.md").read_text(encoding="utf-8") == extra["roadmap/chapter/notes.md"]


def test_a_moved_article_keeps_the_brackets_of_its_display_formula(tmp_path: Path) -> None:
    # As on ATLAS's function-field pages: the site reads the block as one formula, so (n) is TeX, not a link to n.
    sums = f"# Sums\n\nFor every monic $f$,\n\n{ATLAS_FORMULA}\n"
    blueprint = _vault(tmp_path, {"roadmap/chapter/sums.md": sums, **OTHER})

    plan = _move(blueprint, "roadmap/chapter/sums.md", "roadmap/other/sums.md")

    assert (blueprint / "roadmap/other/sums.md").read_text(encoding="utf-8") == sums
    left = [warning for warning in plan.warnings if warning.startswith("roadmap/chapter/sums.md:")]
    assert [warning.split(":")[1] for warning in left] == ["5", "6"]
    assert all("is left as written" in warning and "math" in warning for warning in left)


def test_a_read_back_card_linking_the_article_is_named_and_left(tmp_path: Path) -> None:
    card = f"{move.READBACKS_DIR}/af_0123456789abcdef01234567/card.md"
    blueprint = _vault(tmp_path, {card: "# Card\n\nRead from [the lemma](../../roadmap/chapter/lemma.md).\n"})
    before = (blueprint / card).read_bytes()

    plan = _move(blueprint, "roadmap/chapter/lemma.md", "roadmap/chapter/l.md")

    assert f"{card}: links to what this moves; read-backs keep their bytes" in plan.warnings
    assert (blueprint / card).read_bytes() == before


@pytest.mark.parametrize(
    ("body", "new"),
    [
        # The site's converter keeps the block as raw HTML, while GitHub, where a card is read, shows the link.
        ('<div align="center">\n\n[the lemma](../../roadmap/chapter/lemma.md)\n\n</div>\n', "roadmap/chapter/l.md"),
        # The new destination would open a code span the card closes later.
        ("Read from [the lemma](../../roadmap/chapter/lemma.md) and `code`.\n", "roadmap/chapter/le`mma.md"),
    ],
)
def test_a_read_back_card_linking_the_article_where_no_place_can_take_its_new_name_is_named(
    tmp_path: Path, body: str, new: str
) -> None:
    card = f"{move.READBACKS_DIR}/af_0123456789abcdef01234567/card.md"
    blueprint = _vault(tmp_path, {card: f"# Card\n\n{body}"})
    before = (blueprint / card).read_bytes()

    plan = _move(blueprint, "roadmap/chapter/lemma.md", new)

    assert f"{card}: links to what this moves; read-backs keep their bytes" in plan.warnings
    assert (blueprint / card).read_bytes() == before


THEOREM = "roadmap/chapter/theorem.md"
CITED = {
    "roadmap/chapter/source#1.txt": "First line.\nSecond line.\n",
    "roadmap/chapter/cited.md": APPROVED + "# Cited\n\nA claim.\n\n## Sources\n\n- [Source](source%231.txt#L1-L2)\n",
}


@pytest.mark.parametrize(
    ("extra", "old", "new", "node_id"),
    [
        ({THEOREM: APPROVED + "# Theorem\n\nBy [the lemma](lemma.md).\n"}, "lemma.md", "l.md", "theorem"),
        ({THEOREM: APPROVED + "# On [the lemma](lemma.md)\n\nA claim.\n"}, "lemma.md", "l.md", "theorem"),
        (CITED, "README.md", "../part/README.md", "cited"),
    ],
    ids=["statement", "title", "passage"],
)
def test_an_approval_whose_material_the_move_changes_drifts(
    tmp_path: Path, extra: dict[str, str], old: str, new: str, node_id: str
) -> None:
    # A link in the statement or the title, or the place of the passage cited, is part of what the approval hashes.
    blueprint = _vault(tmp_path, extra, annotated=tuple(extra))

    plan = _plan(blueprint, f"roadmap/chapter/{old}", f"roadmap/chapter/{new}")

    assert f"chapter/{node_id}: {DRIFTS} it cites" in plan.warnings


def test_atlas_and_structure_that_name_the_article_are_reported_not_rewritten(tmp_path: Path) -> None:
    blueprint = _vault(tmp_path)
    atlas = '{"schema": "autoform-atlas/v1", "areas": {"Algebra": ["chapter\\/lemma"]}}'
    (blueprint / "atlas.json").write_text(atlas, encoding="utf-8")
    structure = "# Structure\n\n- [lemma.md](roadmap/chapter/lemma.md)\n"
    (blueprint / "structure.md").write_text(structure, encoding="utf-8")
    assert load_graph(blueprint).nodes["chapter/lemma"].area == "Algebra"

    # The area atlas.json gave is lost until someone edits it, which the move does not wait for.
    plan = _move(blueprint, "roadmap/chapter/lemma.md", "roadmap/chapter/l.md")

    assert "atlas.json names chapter/lemma: edit it, or run its generator again" in plan.warnings
    assert "structure.md lists the articles by path: regenerate it" in plan.warnings
    assert (blueprint / "atlas.json").read_text(encoding="utf-8") == atlas
    assert (blueprint / "structure.md").read_text(encoding="utf-8") == structure


def test_an_unpublished_article_has_no_address_to_lose(tmp_path: Path) -> None:
    drafts = {
        "roadmap/drafts/README.md": "---\npublished: false\n---\n\n# Drafts\n\n- [Draft](draft.md)\n",
        "roadmap/drafts/draft.md": "# Draft\n\nA draft.\n",
    }
    blueprint = _vault(tmp_path, drafts)

    plan = _plan(blueprint, "roadmap/drafts/draft.md", "roadmap/drafts/sketch.md")

    assert not [warning for warning in plan.warnings if "new addresses" in warning]


def test_a_move_that_reads_back_otherwise_is_undone(tmp_path: Path) -> None:
    blueprint = _vault(tmp_path)
    before = _bytes(blueprint)
    plan = _plan(blueprint, "roadmap/chapter/lemma.md", "roadmap/chapter/l.md")
    # Written otherwise than planned: the lemma's title changes, and the result, whose links the move rewrites, has
    # another summary and loses its dependency.
    lemma, result = blueprint / "roadmap/chapter/l.md", blueprint / "roadmap/chapter/result.md"
    plan.changes[lemma] = plan.changes[lemma].replace(b"# Lemma", b"# Other")
    plan.changes[result] = plan.changes[result].replace(b"A result", b"A theorem").replace(b"- [Lemma](l.md)\n", b"")

    issues = _undone(plan)

    assert "chapter/l: its title reads back otherwise" in issues
    assert "chapter/result: its summary reads back otherwise" in issues
    assert "chapter/result: its dependencies read back otherwise" in issues
    assert issues[-1] == "nothing moved"
    assert _bytes(blueprint) == before


#: Another article, which OTHER_ROW annotates.
ANOTHER = {
    "roadmap/chapter/README.md": VAULT["roadmap/chapter/README.md"] + "- [Other](other.md)\n",
    "roadmap/chapter/other.md": "---\narticle_id: af_0123456789abcdef01234567\n---\n\n# Other\n\nAnother result.\n",
}
OTHER_ROW = {
    # The article's facts then come from its annotation, so its article_id is here too.
    "id": "af_0123456789abcdef01234567",
    "subject": [{"type": "generic", "uri": "../../../roadmap/chapter/other.md"}],
    "object": {"type": "generic", "uri": "../../../roadmap/chapter/lemma.md"},
}


#: The same annotation in a file that is not the article's own, as a file annotating several articles is.
SHARED_ROW = {
    **OTHER_ROW,
    "subject": [{"type": "generic", "uri": "../roadmap/chapter/other.md"}],
    "object": {"type": "generic", "uri": "../roadmap/chapter/lemma.md"},
}


#: A row that only cites the lemma, so it holds none of the facts the read-back compares, in a file annotating several
#: articles and in one beside the lemma's own.
CITING = {
    "subject": [{"type": "generic", "uri": "../roadmap/chapter/lemma.md"}],
    "object": {"type": "generic", "uri": "../sources/notes.md"},
}
CITING_BESIDE = {
    "subject": [{"type": "generic", "uri": "../../../roadmap/chapter/lemma.md"}],
    "object": {"type": "generic", "uri": "../../../sources/notes.md"},
}


def test_an_annotation_not_read_once_moved_undoes_the_move(tmp_path: Path) -> None:
    blueprint = _vault(tmp_path, OTHER)
    _migrated(blueprint, "roadmap/chapter/lemma.md")
    before = _bytes(blueprint)
    plan = _plan(blueprint, "roadmap/chapter/lemma.md", "roadmap/other/lemma.md")
    # Written as it was, its subject names the old path.
    plan.changes[blueprint / "links/roadmap/other/lemma.jsonl"] = before["links/roadmap/chapter/lemma.jsonl"]

    issues = _undone(plan)

    assert "links/roadmap/other/lemma.jsonl: not read as its article's annotation once moved" in issues
    assert _bytes(blueprint) == before


@pytest.mark.parametrize(
    ("extra", "old", "new", "written", "row"),
    [
        (
            {"links/shared.jsonl": json.dumps(CITING) + "\n", **OTHER},
            "roadmap/chapter/lemma.md",
            "roadmap/other/lemma.md",
            "links/shared.jsonl",
            CITING,
        ),
        (
            {"links/roadmap/chapter/hand.jsonl": json.dumps(CITING_BESIDE) + "\n"},
            "roadmap/chapter/README.md",
            "roadmap/part/README.md",
            "links/roadmap/part/hand.jsonl",
            CITING_BESIDE,
        ),
        (
            {"links/roadmap/chapter/other.jsonl": json.dumps(OTHER_ROW) + "\n", **ANOTHER},
            "roadmap/chapter/lemma.md",
            "roadmap/chapter/l.md",
            "links/roadmap/chapter/other.jsonl",
            {**OTHER_ROW, "subject": [{"type": "generic", "uri": "../../../roadmap/chapter/missing.md"}]},
        ),
    ],
    ids=["shared", "carried", "another-article"],
)
def test_any_annotation_file_the_move_writes_must_still_be_read_as_its_articles(
    tmp_path: Path, extra: dict[str, str], old: str, new: str, written: str, row: dict[str, object]
) -> None:
    # Written as it was, or with another subject, the row names no page of its article once moved; it only cites, or
    # the page repeats its facts, so no fact the read-back compares shows that.
    blueprint = _vault(tmp_path, extra)
    before = _bytes(blueprint)
    plan = _plan(blueprint, old, new)
    plan.changes[blueprint / written] = (json.dumps(row) + "\n").encode()

    assert f"{written}: not read as its article's annotation once moved" in _undone(plan)
    assert _bytes(blueprint) == before


def test_an_interrupted_move_is_undone(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    blueprint = _vault(tmp_path)
    before = _bytes(blueprint)
    plan = _plan(blueprint, "roadmap/chapter/lemma.md", "roadmap/chapter/l.md")
    Faults(monkeypatch).at("move read-back", raises=KeyboardInterrupt)

    with pytest.raises(KeyboardInterrupt) as stopped:
        apply_move(plan)

    assert stopped.value.__notes__ == ["nothing moved"]
    assert _bytes(blueprint) == before


def test_a_page_the_writers_undo_removed_is_left_to_another_run(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Ctrl-C inside the write: the writer's own undo removes the moved page, which another run then writes again
    with this move's bytes, and the move's cleanup leaves it: the file may be that run's."""

    blueprint = _vault(tmp_path)
    plan = _plan(blueprint, "roadmap/chapter/lemma.md", "roadmap/chapter/l.md")
    moved = blueprint / "roadmap/chapter/l.md"
    theirs: list[bytes] = []
    faults = Faults(monkeypatch)
    faults.at("write", name="result.md", raises=KeyboardInterrupt)
    # Another run writes the page this undo has just removed.
    faults.at(
        "remove",
        path=moved,
        nth=1,
        before=lambda: theirs.append(moved.read_bytes()),
        after=lambda: moved.write_bytes(theirs[0]),
    )

    with pytest.raises(KeyboardInterrupt) as stopped:
        apply_move(plan)

    assert stopped.value.__notes__ == ["nothing moved"]
    assert theirs
    assert moved.read_bytes() == theirs[0]
    assert (blueprint / "roadmap/chapter/lemma.md").read_bytes() == VAULT["roadmap/chapter/lemma.md"].encode()


def test_a_file_the_undo_cannot_put_back_keeps_its_new_copy(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    # The read-back fails, and the lemma's old path cannot take it back, as on a full disk: its new copy stays.
    blueprint = _vault(tmp_path)
    plan = _plan(blueprint, "roadmap/chapter/lemma.md", "roadmap/chapter/l.md")
    lemma = blueprint / "roadmap/chapter/lemma.md"
    faults = Faults(monkeypatch)
    faults.at("move read-back", returns=["chapter/l: reads back otherwise"])
    faults.at("write", path=lemma, raises=OSError("No space left on device"))

    with pytest.raises(MoveError) as undone:
        apply_move(plan)

    # The copy kept holds the article, so it is no file left otherwise than it was.
    assert list(undone.value.issues) == [
        "chapter/l: reads back otherwise",
        "roadmap/chapter/l.md: kept, since roadmap/chapter/lemma.md could not be restored",
        "roadmap/chapter/lemma.md: could not be restored: No space left on device",
    ]
    assert undone.value.left == ("roadmap/chapter/lemma.md",)
    assert (blueprint / "roadmap/chapter/l.md").read_text(encoding="utf-8") == VAULT["roadmap/chapter/lemma.md"]
    assert (blueprint / "roadmap/chapter/result.md").read_text(encoding="utf-8") == VAULT["roadmap/chapter/result.md"]


def test_an_interrupted_move_keeps_a_new_copy_its_old_path_cannot_take_back(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    # Ctrl-C just after the lemma's old path goes, and that path cannot take it back: the writer's own undo keeps the
    # new copy, and so does the move's, with the mode the lemma had.
    blueprint = _vault(tmp_path)
    lemma = blueprint / "roadmap/chapter/lemma.md"
    lemma.chmod(0o755)
    plan = _plan(blueprint, "roadmap/chapter/lemma.md", "roadmap/chapter/l.md")
    faults = Faults(monkeypatch)
    faults.at("remove", raises_after=KeyboardInterrupt)
    faults.at("write", path=lemma, raises=OSError("No space left on device"))

    with pytest.raises(KeyboardInterrupt) as stopped:
        apply_move(plan)

    # What the move says replaces the writer's notes, which named the kept copy as not undone.
    assert stopped.value.__notes__ == [
        "roadmap/chapter/l.md: kept, since roadmap/chapter/lemma.md could not be restored",
        "roadmap/chapter/lemma.md: could not be restored: No space left on device",
        "could not restore roadmap/chapter/lemma.md",
    ]
    assert (blueprint / "roadmap/chapter/l.md").read_text(encoding="utf-8") == VAULT["roadmap/chapter/lemma.md"]
    assert _mode(blueprint / "roadmap/chapter/l.md") == 0o755


@pytest.mark.parametrize("stop", ["refused", "interrupted"])
def test_a_moved_defaults_file_its_old_path_cannot_take_back_is_kept(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, stop: str
) -> None:
    # A _defaults.json that a moved folder's mirror carries is a file like any other, not a template the writer made,
    # so its new copy stays while its old path cannot take it back.
    blueprint = _vault(tmp_path)
    old = blueprint / "links/roadmap/chapter/_defaults.json"
    old.parent.mkdir(parents=True)
    defaults = writer.dumps({"object": {"type": "generic", "uri": "https://example.org/notes"}})
    old.write_bytes(defaults)
    plan = _plan(blueprint, "roadmap/chapter/README.md", "roadmap/part/README.md")
    faults = Faults(monkeypatch)
    faults.at("write", path=old, raises=OSError("No space left on device"))
    if stop == "interrupted":
        faults.at("remove", path=old, raises_after=KeyboardInterrupt)
    else:
        faults.at("move read-back", returns=["part: reads back otherwise"])

    with pytest.raises((MoveError, KeyboardInterrupt)) as stopped:
        apply_move(plan)

    said = stopped.value.issues if isinstance(stopped.value, MoveError) else stopped.value.__notes__
    kept = "links/roadmap/part/_defaults.json: kept, since links/roadmap/chapter/_defaults.json could not be restored"
    assert kept in said
    assert (blueprint / "links/roadmap/part/_defaults.json").read_bytes() == defaults
    assert (blueprint / "roadmap/chapter/README.md").read_text(encoding="utf-8") == VAULT["roadmap/chapter/README.md"]


def test_a_second_interrupt_during_the_undo_still_removes_the_new_copies(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    # Ctrl-C once the move is written, and again as its undo puts the lemma back: the undo goes over every step once
    # more, the lemma's new copy among them.
    blueprint = _vault(tmp_path)
    before = _bytes(blueprint)
    plan = _plan(blueprint, "roadmap/chapter/lemma.md", "roadmap/chapter/l.md")
    lemma = blueprint / "roadmap/chapter/lemma.md"
    faults = Faults(monkeypatch)
    faults.at("move read-back", raises=KeyboardInterrupt)
    stops = faults.at("write", path=lemma, nth=1, raises=KeyboardInterrupt)

    with pytest.raises(KeyboardInterrupt) as stopped:
        apply_move(plan)

    assert stops.fired
    assert stopped.value.__notes__ == ["nothing moved"]
    assert _bytes(blueprint) == before


def test_an_interrupted_move_its_own_undo_restores_says_only_that_nothing_moved(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    # Ctrl-C just after the lemma's old path goes, which the writer's own undo finds busy: the move's undo puts it back,
    # so what the writer noted holds no longer.
    blueprint = _vault(tmp_path)
    before = _bytes(blueprint)
    plan = _plan(blueprint, "roadmap/chapter/lemma.md", "roadmap/chapter/l.md")
    lemma = blueprint / "roadmap/chapter/lemma.md"
    faults = Faults(monkeypatch)
    faults.at("remove", path=lemma, raises_after=KeyboardInterrupt)
    busy = faults.at("write", path=lemma, nth=1, raises=OSError("Resource busy"))

    with pytest.raises(KeyboardInterrupt) as stopped:
        apply_move(plan)

    assert busy.fired
    assert stopped.value.__notes__ == ["nothing moved"]
    assert _bytes(blueprint) == before


def test_a_new_copy_removed_while_its_old_path_stays_empty_is_named_lost(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    # Were the copy undone before its old path refused the file, neither would hold it, and the error says so.
    blueprint = _vault(tmp_path)
    plan = _plan(blueprint, "roadmap/chapter/lemma.md", "roadmap/chapter/l.md")
    lemma = blueprint / "roadmap/chapter/lemma.md"

    def copy_first(undo, steps: list[writer.Written], finished: set[writer.Written] | None = None) -> None:
        undo([step for step in steps if step.path != lemma], finished)
        stuck = [step for step in steps if step.path == lemma]
        raise writer.AnnotationWriteError([f"{lemma}: not undone: No space left on device"], stuck)

    faults = Faults(monkeypatch)
    faults.at("move read-back", returns=["chapter/l: reads back otherwise"])
    faults.at("undo", instead=copy_first)

    with pytest.raises(MoveError) as undone:
        apply_move(plan)

    lost = "roadmap/chapter/l.md: removed, though roadmap/chapter/lemma.md could not be restored, so it is lost"
    assert lost in undone.value.issues
    assert undone.value.left == ("roadmap/chapter/lemma.md",)


def test_a_new_copy_the_undo_cannot_remove_is_left_beside_the_file_put_back(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    blueprint = _vault(tmp_path)
    plan = _plan(blueprint, "roadmap/chapter/lemma.md", "roadmap/chapter/l.md")
    copy = blueprint / "roadmap/chapter/l.md"
    faults = Faults(monkeypatch)
    faults.at("move read-back", returns=["chapter/l: reads back otherwise"])
    faults.at("remove", path=copy, raises=OSError("Resource busy"))

    with pytest.raises(MoveError) as undone:
        apply_move(plan)

    beside = "roadmap/chapter/l.md: could not be removed, beside roadmap/chapter/lemma.md: Resource busy"
    assert beside in undone.value.issues
    assert undone.value.left == ("roadmap/chapter/l.md",)
    assert (blueprint / "roadmap/chapter/lemma.md").read_text(encoding="utf-8") == VAULT["roadmap/chapter/lemma.md"]


@pytest.mark.parametrize("copy", ["roadmap/chapter/l.md", "links/roadmap/chapter/l.jsonl"], ids=["page", "record"])
def test_a_new_copy_another_run_changed_is_left_beside_the_file_put_back(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, copy: str
) -> None:
    # Another run edits a new copy before the read-back fails: its old path still takes the file back, as the rest of
    # the move goes back to the old names, and the article reads its facts there; the edited copy is left beside it.
    blueprint = _vault(tmp_path)
    _migrated(blueprint, "roadmap/chapter/lemma.md")
    plan = _plan(blueprint, "roadmap/chapter/lemma.md", "roadmap/chapter/l.md")
    edited = blueprint / copy

    def another_run_edits() -> None:
        data = edited.read_bytes()
        edited.write_bytes(data.replace(b"A lemma.", b"A lemma, edited.").replace(b'"cited"', b'"bridged"'))

    Faults(monkeypatch).at("move read-back", before=another_run_edits, returns=["chapter/l: reads back otherwise"])

    with pytest.raises(MoveError) as undone:
        apply_move(plan)

    old = copy.replace("/l.", "/lemma.")
    beside = f"{copy}: could not be removed, beside {old}: it changed while it was written; run the command again"
    assert beside in undone.value.issues
    assert undone.value.left == (copy,)
    assert load_graph(blueprint).nodes["chapter/lemma"].origin == "cited"


def test_an_old_path_another_run_writes_again_keeps_the_new_copy(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    # Another run writes the lemma's old path again before the read-back fails: the undo cannot put the file back
    # there, so its new copy stays, holding the article.
    blueprint = _vault(tmp_path)
    plan = _plan(blueprint, "roadmap/chapter/lemma.md", "roadmap/chapter/l.md")
    lemma = blueprint / "roadmap/chapter/lemma.md"
    Faults(monkeypatch).at(
        "move read-back",
        before=lambda: lemma.write_text("# Lemma\n\nTheirs.\n", encoding="utf-8"),
        returns=["chapter/l: reads back otherwise"],
    )

    with pytest.raises(MoveError) as undone:
        apply_move(plan)

    assert list(undone.value.issues) == [
        "chapter/l: reads back otherwise",
        "roadmap/chapter/l.md: kept, since roadmap/chapter/lemma.md could not be restored",
        "roadmap/chapter/lemma.md: could not be restored: it changed while it was written; run the command again",
    ]
    assert undone.value.left == ("roadmap/chapter/lemma.md",)
    assert (blueprint / "roadmap/chapter/l.md").read_text(encoding="utf-8") == VAULT["roadmap/chapter/lemma.md"]
    assert lemma.read_text(encoding="utf-8") == "# Lemma\n\nTheirs.\n"


def test_an_old_path_another_run_changes_once_put_back_keeps_the_new_copy(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    # The undo puts the lemma back; another run changes it there, and Ctrl-C stops the undo before it removes the new
    # copy. The lemma is that run's now, so its second pass keeps the new copy, which still holds the article.
    blueprint = _vault(tmp_path)
    plan = _plan(blueprint, "roadmap/chapter/lemma.md", "roadmap/chapter/l.md")
    lemma, copy = blueprint / "roadmap/chapter/lemma.md", blueprint / "roadmap/chapter/l.md"
    faults = Faults(monkeypatch)
    faults.at("move read-back", returns=["chapter/l: reads back otherwise"])
    faults.at(
        "remove",
        path=copy,
        nth=1,
        before=lambda: lemma.write_text("# Lemma\n\nTheirs.\n", encoding="utf-8"),
        raises=KeyboardInterrupt,
    )

    with pytest.raises(KeyboardInterrupt) as stopped:
        apply_move(plan)

    notes = stopped.value.__notes__
    beside = "roadmap/chapter/l.md: could not be removed, beside roadmap/chapter/lemma.md: "
    assert [note for note in notes if note.startswith(beside) and note.endswith("stays, and this holds its facts too")]
    assert "could not restore roadmap/chapter/l.md" in notes
    assert copy.read_text(encoding="utf-8") == VAULT["roadmap/chapter/lemma.md"]
    assert lemma.read_text(encoding="utf-8") == "# Lemma\n\nTheirs.\n"


def test_an_undo_stopped_just_after_it_put_a_file_back_says_what_the_disk_holds(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    # Ctrl-C once the move is written, again as the undo puts the lemma back, and a third time just after its second
    # pass has: the lemma is back, with its mode, and its new copy beside it is left, not kept.
    blueprint = _vault(tmp_path)
    lemma = blueprint / "roadmap/chapter/lemma.md"
    lemma.chmod(0o755)
    plan = _plan(blueprint, "roadmap/chapter/lemma.md", "roadmap/chapter/l.md")
    faults = Faults(monkeypatch)
    faults.at("move read-back", raises=KeyboardInterrupt)
    faults.at("write", path=lemma, nth=1, raises=KeyboardInterrupt)  # before the first pass puts it back
    faults.at("write", path=lemma, raises_after=KeyboardInterrupt)  # just after every later one does

    with pytest.raises(KeyboardInterrupt) as stopped:
        apply_move(plan)

    notes = stopped.value.__notes__
    assert "roadmap/chapter/l.md: could not be removed, beside roadmap/chapter/lemma.md: interrupted" in notes
    assert "could not restore roadmap/chapter/l.md" in notes
    assert not [note for note in notes if "lemma.md: could not be restored" in note or note.endswith("/lemma.md")]
    assert lemma.read_text(encoding="utf-8") == VAULT["roadmap/chapter/lemma.md"]
    assert _mode(lemma) == 0o755


def test_a_stop_while_the_undo_gives_files_their_modes_still_says_what_it_restored(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    blueprint = _vault(tmp_path)
    before = _bytes(blueprint)
    plan = _plan(blueprint, "roadmap/chapter/lemma.md", "roadmap/chapter/l.md")
    real_chmod, undoing = os.chmod, []

    def stop_once(*args: object, **kwargs: object) -> None:
        if undoing == [True]:
            undoing.append(False)
            raise KeyboardInterrupt
        real_chmod(*args, **kwargs)

    Faults(monkeypatch).at("move read-back", before=lambda: undoing.append(True), raises=KeyboardInterrupt)
    monkeypatch.setattr(os, "chmod", stop_once)

    with pytest.raises(KeyboardInterrupt) as stopped:
        apply_move(plan)

    stopped_at = "interrupted while restoring modes; some files may have the default mode"
    assert stopped.value.__notes__ == [stopped_at, "nothing moved"]
    assert _bytes(blueprint) == before


def test_an_interrupt_before_the_old_paths_go_leaves_them_in_place(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    # Old paths go last, so Ctrl-C at the last edit finds the lemma where it was, with nothing to put back.
    blueprint = _vault(tmp_path)
    before = _bytes(blueprint)
    plan = _plan(blueprint, "roadmap/chapter/lemma.md", "roadmap/chapter/l.md")
    faults = Faults(monkeypatch)
    faults.at("write", path=blueprint / "roadmap/chapter/lemma.md", raises=OSError("No space left on device"))
    faults.at("write", name="notes.md", raises=KeyboardInterrupt)

    with pytest.raises(KeyboardInterrupt) as stopped:
        apply_move(plan)

    assert stopped.value.__notes__ == ["nothing moved"]
    assert _bytes(blueprint) == before


def test_a_stop_while_a_refused_write_is_undone_keeps_modes_and_says_so(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    blueprint = _vault(tmp_path, {"roadmap/chapter/plot.py": "print('plot')\n"})
    (blueprint / "roadmap/chapter/plot.py").chmod(0o755)
    before = _bytes(blueprint)
    plan = _plan(blueprint, "roadmap/chapter/README.md", "roadmap/part/README.md")
    faults = Faults(monkeypatch)
    faults.at("move modes", raises=MoveError(["roadmap/part/plot.py: its mode could not be kept: denied"]))
    faults.at("undo", nth=1, raises_after=KeyboardInterrupt)

    with pytest.raises(KeyboardInterrupt) as stopped:
        apply_move(plan)

    assert stopped.value.__notes__ == ["nothing moved"]
    assert _bytes(blueprint) == before
    assert _mode(blueprint / "roadmap/chapter/plot.py") == 0o755


WRAPPED_ITEM = "# Chapter\n\n- [The lemma on finite generation of\n  modules](lemma.md)\n- [Result](result.md)\n"
CLIPPED = (
    "# Result\n\nThis follows from [the main\nlemma](lemma.md) and then "
    + " ".join(f"w{n}" for n in range(120))
    + ".\n"
)


@pytest.mark.parametrize(
    ("name", "text"),
    [("roadmap/chapter/README.md", WRAPPED_ITEM), ("roadmap/chapter/result.md", CLIPPED)],
    ids=["part-of-a-link", "clipped"],
)
def test_a_summary_holding_a_destination_reads_back_alike(tmp_path: Path, name: str, text: str) -> None:
    # The summary keeps a wrapped link's destination, or the end of one, and a clip that falls elsewhere once the
    # destination is longer; neither is a difference the move made.
    blueprint = _vault(tmp_path, {name: text, **OTHER})

    _move(blueprint, "roadmap/chapter/lemma.md", "roadmap/other/l.md")

    assert "../other/l.md" in (blueprint / name).read_text(encoding="utf-8")


@pytest.mark.parametrize(
    ("book", "text"),
    [
        ("Book (2001).md", "# On [the book](<../../sources/Book (2001).md>)\n\nA result.\n"),
        ("Book 2001).md", "# Result\n\nAs [the\nbook](<../../sources/Book 2001).md>) shows.\n"),
        ("Book (2001).md", "# Result\n\nAs [the book](<../../sources/Book (2001).md>) shows.\n"),
    ],
    ids=["title", "wrapped", "one-line"],
)
def test_an_angle_destination_holding_a_parenthesis_reads_back_alike(tmp_path: Path, book: str, text: str) -> None:
    # It ends at its '>', not at the first ')' it holds. The title keeps every link and the summary one that wraps,
    # while a one-line link in the summary leaves the destination's end past that ')', which the new one, encoded,
    # does not have: the page reads as it did but for the destination.
    extra = {f"sources/{book}": "# Book\n", "roadmap/chapter/part/README.md": "# Part\n\nA part.\n"}
    blueprint = _vault(tmp_path, {**extra, "roadmap/chapter/result.md": text})

    _move(blueprint, "roadmap/chapter/result.md", "roadmap/chapter/part/result.md")

    assert "chapter/part/result" in load_graph(blueprint).nodes


def test_two_spellings_of_one_source_read_back_as_one(tmp_path: Path) -> None:
    use = "# Use\n\nA use.\n\n## Sources\n\n- [Lemma](lemma.md)\n- [Lemma again](./lemma.md)\n"
    blueprint = _vault(tmp_path, {"roadmap/chapter/use.md": use, **OTHER})

    _move(blueprint, "roadmap/chapter/lemma.md", "roadmap/other/l.md")

    assert load_graph(blueprint).nodes["chapter/use"].sources == ("../other/l.md",)


def test_a_destination_still_naming_its_file_stays_as_written(tmp_path: Path) -> None:
    # In a folder that moves, a link to a file that moves with it names it still, as does an image no reader counts,
    # and a reference in its mirror to a file beside it there.
    lemma = "# Lemma\n\nA lemma, by [the result](./result.md).\n\n![Figure](./figure.png)\n"
    row = {
        "subject": [{"type": "generic", "uri": "../../../roadmap/chapter/lemma.md"}],
        "object": {"type": "generic", "uri": "https://example.org/notes", "location": {"profile": "./profile.txt"}},
    }
    extra = {
        "roadmap/chapter/lemma.md": lemma,
        "roadmap/chapter/figure.png": "picture",
        "links/roadmap/chapter/lemma.jsonl": json.dumps(row) + "\n",
        "links/roadmap/chapter/profile.txt": "a profile\n",
    }
    blueprint = _vault(tmp_path, extra)

    plan = _move(blueprint, "roadmap/chapter/README.md", "roadmap/part/README.md")

    assert (blueprint / "roadmap/part/lemma.md").read_text(encoding="utf-8") == lemma
    assert not [warning for warning in plan.warnings if "figure.png" in warning]
    moved = json.loads((blueprint / "links/roadmap/part/lemma.jsonl").read_text(encoding="utf-8"))
    assert moved["subject"][0]["uri"] == "../../../roadmap/part/lemma.md"
    assert moved["object"]["location"]["profile"] == "./profile.txt"


@pytest.mark.parametrize(
    ("name", "text", "rebased"),
    [
        ("sources/through.md", "See [other](../roadmap/chapter/../other/README.md).\n", "../roadmap/other/README.md"),
        (
            "roadmap/other/use.md",
            "# Use\n\nA use.\n\n## Sources\n\n- [Notes](../chapter/../../sources/notes.md)\n",
            "../../sources/notes.md",
        ),
    ],
    ids=["prose", "sources"],
)
def test_a_link_that_steps_out_of_a_moved_folder_is_rebased(tmp_path: Path, name: str, text: str, rebased: str) -> None:
    # It names a file that stays, but the disk resolves `chapter/..` only while that folder is there, so check, which
    # reads a source link on the disk, would no longer find it.
    blueprint = _vault(tmp_path, {**OTHER, name: text})

    _move(blueprint, "roadmap/chapter/README.md", "roadmap/part/README.md")

    assert f"]({rebased})" in (blueprint / name).read_text(encoding="utf-8")
    assert main(["check", str(blueprint)]) == 0


CAPITALS = "only through other capitals, which a disk that keeps case does not follow"
FOLDER_MOVE = ("roadmap/chapter/README.md", "roadmap/part/README.md")
LEMMA_MOVE = ("roadmap/chapter/lemma.md", "roadmap/other/lemma.md")


@pytest.mark.parametrize(
    ("moved", "name", "text", "spot", "named"),
    [
        (
            LEMMA_MOVE,
            "sources/case.md",
            "# Case\n\nSee [the lemma](../roadmap/chapter/Lemma.md).\n",
            "sources/case.md:3: ../roadmap/chapter/Lemma.md",
            "roadmap/chapter/lemma.md",
        ),
        (
            LEMMA_MOVE,
            "roadmap/other/cite.md",
            "# Cite\n\nA claim.\n\n## Sources\n\n- [The lemma](../chapter/Lemma.md)\n",
            "roadmap/other/cite.md:7: ../chapter/Lemma.md",
            "roadmap/chapter/lemma.md",
        ),
        (
            LEMMA_MOVE,
            "roadmap/chapter/lemma.md",
            "# Lemma\n\nA lemma, as [this page](Lemma.md#statement) says.\n",
            "roadmap/chapter/lemma.md:3: Lemma.md#statement",
            "roadmap/chapter/lemma.md",
        ),
        (
            FOLDER_MOVE,
            "sources/case.md",
            "# Case\n\nSee [the chapter](../roadmap/Chapter/).\n",
            "sources/case.md:3: ../roadmap/Chapter/",
            "roadmap/chapter",
        ),
        (
            FOLDER_MOVE,
            "sources/case.md",
            "# Case\n\nSee [a note](../roadmap/Chapter/missing.md).\n",
            "sources/case.md:3: ../roadmap/Chapter/missing.md",
            "roadmap/chapter/missing.md",
        ),
    ],
    ids=["prose", "sources", "own-page", "folder", "missing"],
)
def test_a_link_to_what_moves_through_other_capitals_is_named_and_left(
    tmp_path: Path, moved: tuple[str, str], name: str, text: str, spot: str, named: str
) -> None:
    # A disk that ignores case, as the Mac's does, reads it as naming what moves, and one that keeps case as naming
    # nothing, so the move cannot tell which the author meant.
    blueprint = _vault(tmp_path, {**OTHER, name: text})

    plan = _move(blueprint, *moved)

    left = [warning for warning in plan.warnings if CAPITALS in warning]
    assert left == [f"{spot} is left as written, since it names {named} {CAPITALS}"]
    assert (blueprint / (moved[1] if name == moved[0] else name)).read_text(encoding="utf-8") == text


def test_a_folder_of_its_own_with_other_capitals_is_not_what_moves(tmp_path: Path) -> None:
    # On a disk that keeps case, roadmap/Chapter can be a folder beside roadmap/chapter, and a link into it names it.
    (tmp_path / "probe").touch()
    if (tmp_path / "PROBE").exists():
        pytest.skip("a disk that ignores case holds no two folders whose names differ only in case")
    text = "# Case\n\nSee [the notes](../roadmap/Chapter/notes.txt).\n"
    blueprint = _vault(tmp_path, {"roadmap/Chapter/notes.txt": "Notes.\n", "sources/case.md": text})

    plan = _move(blueprint, *FOLDER_MOVE)

    assert not [warning for warning in plan.warnings if CAPITALS in warning]
    assert (blueprint / "sources/case.md").read_text(encoding="utf-8") == text


USE = "# Use\n\nA use.\n\n"


@pytest.mark.parametrize(
    ("name", "text", "rebased"),
    [
        ("sources/through.md", "See [other](../roadmap/Chapter/../other/README.md).\n", "../roadmap/other/README.md"),
        (
            "roadmap/other/use.md",
            f"{USE}## Sources\n\n- [Notes](../Chapter/../../sources/notes.md)\n",
            "../../sources/notes.md",
        ),
        (
            "roadmap/other/use.md",
            f"{USE}## Informally uses\n\n- [Target](../Chapter/../other/target.md)\n",
            "target.md",
        ),
        (
            "roadmap/other/use.md",
            f"{USE}## Depends on\n\n- [The\n  target](../Chapter/../other/target.md)\n",
            "target.md",
        ),
    ],
    ids=["prose", "sources", "informal", "wrapped-dependency"],
)
def test_a_step_out_of_a_moved_folder_in_other_capitals_is_rebased_where_the_disk_reads_it_so(
    tmp_path: Path, name: str, text: str, rebased: str
) -> None:
    # A disk that ignores case, as the Mac's does, reads `Chapter/..` as `chapter/..`, which resolves only while that
    # folder is there. One that keeps case finds no roadmap/Chapter, so the link names nothing before the move or after
    # it; rebased, it would name a file, and the graph would read otherwise.
    (tmp_path / "probe").touch()
    caseless = (tmp_path / "PROBE").exists()
    blueprint = _vault(tmp_path, {**OTHER, "roadmap/other/target.md": "# Target\n\nA target.\n", name: text})
    checked = main(["check", str(blueprint)])

    _move(blueprint, *FOLDER_MOVE)

    written = (blueprint / name).read_text(encoding="utf-8")
    assert (f"]({rebased})" in written) if caseless else (written == text)
    assert main(["check", str(blueprint)]) == checked


def test_a_move_the_graph_refuses_once_written_is_undone(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    blueprint = _vault(tmp_path)
    before = _bytes(blueprint)
    plan = _plan(blueprint, "roadmap/chapter/lemma.md", "roadmap/chapter/l.md")

    def refused(blueprint_dir: Path) -> None:
        raise GraphValidationError(["chapter/l: refused"])

    monkeypatch.setattr(move, "load_graph", refused)

    assert _undone(plan) == ["chapter/l: refused", "nothing moved"]
    assert _bytes(blueprint) == before


NOTE = "# Lemma notes\n\nTried induction; see [the result](../../roadmap/chapter/result.md).\n"
CARD = '---\nschema: autoform-readback/v2\ndeclaration: "Project.lemma"\n---\n\nA card.\n'
LEGACY_CARD = (
    '---\nschema: autoform-readback/v1\narticle_id: "af_0123456789abcdef01234567"\ndeclaration: "Project.other"\n'
    "---\n\nA card.\n"
)
#: The lemma's note and card named by its node ID, and those named by an article ID, which name no path.
NAMED = {
    ".implementation-notes/chapter/lemma.md": NOTE,
    "readbacks/chapter/lemma/Project.lemma.md": CARD,
    ".implementation-notes/af_0123456789abcdef01234567.md": "# Other notes\n\nKept.\n",
    "readbacks/af_0123456789abcdef01234567/Project.other.md": LEGACY_CARD,
}


def test_a_moved_article_takes_its_note_and_cards_named_by_its_node_id(tmp_path: Path) -> None:
    # They name the article by its path, so they would name nothing once it moves; those named by an article ID stay.
    blueprint = _vault(tmp_path, {**ANOTHER, **NAMED}, annotated=tuple(ANOTHER))
    kept = {name: data for name, data in _bytes(blueprint).items() if "af_" in name}

    _move(blueprint, "roadmap/chapter/lemma.md", "roadmap/lemma.md")

    moved = _bytes(blueprint)
    assert moved[".implementation-notes/lemma.md"] == NOTE.replace("../../roadmap", "../roadmap").encode()
    assert moved["readbacks/lemma/Project.lemma.md"] == CARD.encode()
    assert not [name for name in moved if "chapter/lemma" in name]
    assert not (blueprint / ".implementation-notes/chapter").exists() and not (blueprint / "readbacks/chapter").exists()
    assert {name: data for name, data in moved.items() if "af_" in name} == kept
    assert sorted(load_readbacks(blueprint)) == [
        ("af_0123456789abcdef01234567", "Project.other"),
        ("lemma", "Project.lemma"),
    ]
    assert not [warning for warning in load_graph(blueprint).warnings if "implementation note" in warning]


def test_a_moved_article_leaves_the_notes_and_cards_of_articles_below_its_path(tmp_path: Path) -> None:
    # roadmap/chapter/lemma/ holds an article of its own, with no README, whose cards sit in the lemma's folder of them.
    x_card = CARD.replace("Project.lemma", "Project.x")
    blueprint = _vault(
        tmp_path,
        {
            "roadmap/chapter/lemma/x.md": "# X\n\nAn x.\n",
            ".implementation-notes/chapter/lemma.md": NOTE,
            ".implementation-notes/chapter/lemma/x.md": "# X notes\n\nKept.\n",
            "readbacks/chapter/lemma/Project.lemma.md": CARD,
            "readbacks/chapter/lemma/x/Project.x.md": x_card,
        },
    )

    _move(blueprint, "roadmap/chapter/lemma.md", "roadmap/lemma.md")

    moved = _bytes(blueprint)
    assert moved[".implementation-notes/chapter/lemma/x.md"] == b"# X notes\n\nKept.\n"
    assert moved["readbacks/chapter/lemma/x/Project.x.md"] == x_card.encode()
    assert sorted(load_readbacks(blueprint)) == [("chapter/lemma/x", "Project.x"), ("lemma", "Project.lemma")]


def test_a_moved_article_takes_its_cards_beside_those_of_articles_below_its_new_path(tmp_path: Path) -> None:
    # readbacks/chapter/lemma2/ holds the cards of an article in roadmap/chapter/lemma2/, and none of the lemma's.
    y_card = CARD.replace("Project.lemma", "Project.y")
    blueprint = _vault(
        tmp_path,
        {
            "roadmap/chapter/lemma2/y.md": "# Y\n\nA y.\n",
            "readbacks/chapter/lemma2/y/Project.y.md": y_card,
            "readbacks/chapter/lemma/Project.lemma.md": CARD,
        },
    )

    _move(blueprint, "roadmap/chapter/lemma.md", "roadmap/chapter/lemma2.md")

    assert sorted(load_readbacks(blueprint)) == [("chapter/lemma2", "Project.lemma"), ("chapter/lemma2/y", "Project.y")]


def test_a_folder_article_takes_its_folders_of_notes_and_cards(tmp_path: Path) -> None:
    blueprint = _vault(
        tmp_path,
        {
            ".implementation-notes/chapter.md": "# Chapter notes\n\nPlans.\n",
            ".implementation-notes/chapter/lemma.md": NOTE,
            "readbacks/chapter/Project.chapter.md": CARD.replace("Project.lemma", "Project.chapter"),
            "readbacks/chapter/lemma/Project.lemma.md": CARD,
        },
    )
    (blueprint / ".implementation-notes/chapter/empty").mkdir()  # moving whole, it goes too

    _move(blueprint, *FOLDER_MOVE)

    moved = _bytes(blueprint)
    assert moved[".implementation-notes/part.md"] == b"# Chapter notes\n\nPlans.\n"
    assert moved[".implementation-notes/part/lemma.md"] == NOTE.replace("chapter/result", "part/result").encode()
    assert not (blueprint / ".implementation-notes/chapter").exists() and not (blueprint / "readbacks/chapter").exists()
    assert sorted(load_readbacks(blueprint)) == [("part", "Project.chapter"), ("part/lemma", "Project.lemma")]
    assert not [warning for warning in load_graph(blueprint).warnings if "implementation note" in warning]


@pytest.mark.parametrize(
    ("taken", "issue"),
    [
        (
            ".implementation-notes/other/lemma.md",
            ".implementation-notes/other/lemma.md: exists, so .implementation-notes/chapter/lemma.md cannot move there",
        ),
        (
            "readbacks/other/lemma/Project.lemma.md",
            "readbacks/other/lemma/Project.lemma.md: exists, so readbacks/chapter/lemma/Project.lemma.md cannot move "
            "there",
        ),
        (
            "readbacks/other/lemma",
            "readbacks/other/lemma: exists, so readbacks/chapter/lemma cannot move there",
        ),
    ],
    ids=["note", "cards", "file-for-cards"],
)
def test_a_note_or_card_already_at_the_new_node_id_refuses_the_move(tmp_path: Path, taken: str, issue: str) -> None:
    # Another article's, or one left behind: either way, not the moved article's to replace.
    blueprint = _vault(tmp_path, {**ANOTHER, **OTHER, **NAMED, taken: "# Left behind\n\nA note.\n"}, annotated=tuple(ANOTHER))
    before = _bytes(blueprint)

    assert _refused(blueprint, *LEMMA_MOVE) == [issue]
    assert _bytes(blueprint) == before


@pytest.mark.parametrize(
    ("place", "issue"),
    [
        (
            lambda blueprint: (blueprint / ".implementation-notes/chapter/lemma.md").symlink_to("../elsewhere.md"),
            ".implementation-notes/chapter/lemma.md: reached through a symbolic link, which a move does not follow",
        ),
        (
            lambda blueprint: (blueprint / ".implementation-notes/chapter/lemma.md").mkdir(parents=True),
            ".implementation-notes/chapter/lemma.md: not a regular file, which a move cannot carry",
        ),
        (
            lambda blueprint: (blueprint / "readbacks/chapter/lemma/Project.lemma.md").symlink_to("../../card.md"),
            "readbacks/chapter/lemma/Project.lemma.md: not a regular file or folder, which a move cannot carry",
        ),
    ],
    ids=["linked-note", "folder-note", "linked-card"],
)
def test_a_note_or_card_a_move_cannot_carry_refuses_it(
    tmp_path: Path, place: Callable[[Path], None], issue: str
) -> None:
    # Folders for them to stand in; the readers skip hidden files.
    blueprint = _vault(tmp_path, {".implementation-notes/chapter/.keep": "", "readbacks/chapter/lemma/.keep": ""})
    place(blueprint)

    assert _refused(blueprint, "roadmap/chapter/lemma.md", "roadmap/lemma.md") == [issue]


def test_a_move_undone_puts_back_its_note_and_cards(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    blueprint = _vault(tmp_path, {**ANOTHER, **NAMED}, annotated=tuple(ANOTHER))
    before = _bytes(blueprint)
    plan = _plan(blueprint, "roadmap/chapter/lemma.md", "roadmap/lemma.md")
    assert {".implementation-notes/lemma.md", "readbacks/lemma/Project.lemma.md"} <= {new for _old, new in plan.renamed}

    def refused(blueprint_dir: Path) -> None:
        raise GraphValidationError(["lemma: refused"])

    monkeypatch.setattr(move, "load_graph", refused)

    assert _undone(plan) == ["lemma: refused", "nothing moved"]
    assert _bytes(blueprint) == before


def _claims(tmp_path: Path, claimed: dict[str, dict[str, str]], age: timedelta = timedelta()) -> str:
    """A folder holding claims-public.json.gz, made *age* ago and listing *claimed*, as --claims takes it."""
    folder = tmp_path / "claims"
    folder.mkdir(exist_ok=True)
    generated = (datetime.now(timezone.utc) - age).isoformat()
    listing = {"schema": "atlas-public-claims/v1", "generated_at": generated, "claimed_ids": claimed}
    (folder / "claims-public.json.gz").write_bytes(gzip.compress(json.dumps(listing).encode()))
    return str(folder)


PR = {"by": "pr#7", "state": "in_work"}
CLAIMED = 'claimed ({"by": "pr#7", "state": "in_work"}); '
HINT = "move it once the claim is released, or pass --allow-claimed if it is yours"


@pytest.mark.parametrize(
    ("target", "page"),
    [
        ("chapter/result", VAULT["roadmap/chapter/result.md"]),
        (
            "af_0123456789abcdef01234567",
            "---\narticle_id: af_0123456789abcdef01234567\n---\n\n" + VAULT["roadmap/chapter/result.md"],
        ),
        ("chapter/lemma", VAULT["roadmap/chapter/result.md"]),
    ],
    ids=["path-id", "article-id", "moved"],
)
def test_a_claim_on_what_the_move_changes_refuses_it_unless_allowed(tmp_path: Path, target: str, page: str) -> None:
    # The lemma's move rewrites the result, claimed by its path ID or its article ID, and moves the lemma itself; the
    # root article, which it leaves as it is, is claimed too.
    blueprint = _vault(tmp_path, {"roadmap/chapter/result.md": page}, annotated=("roadmap/chapter/result.md",))
    claims = _claims(tmp_path, {target: PR, "roadmap": PR})
    before = _bytes(blueprint)

    assert _refused(blueprint, "roadmap/chapter/lemma.md", "roadmap/chapter/l.md", claims=claims) == [
        f"{target}: {CLAIMED}{HINT}"
    ]
    assert _bytes(blueprint) == before
    plan = _plan(blueprint, "roadmap/chapter/lemma.md", "roadmap/chapter/l.md", claims=claims, allow_claimed=True)
    assert plan.claims == "checked"
    assert f"{target}: {CLAIMED}claim overridden by --allow-claimed" in plan.warnings


#: An annotation of the other article's with no object, and the folder default it inherits the lemma as one from.
INHERITING = {
    "links/roadmap/chapter/other.jsonl": json.dumps({"id": OTHER_ROW["id"], "subject": OTHER_ROW["subject"]}) + "\n",
    "links/roadmap/chapter/_defaults.json": json.dumps({"object": OTHER_ROW["object"]}) + "\n",
}


@pytest.mark.parametrize(
    "files",
    [
        {".implementation-notes/af_0123456789abcdef01234567.md": "# Notes\n\nSee [it](../roadmap/chapter/lemma.md).\n"},
        {".implementation-notes/chapter/other.md": "# Notes\n\nSee [it](../../roadmap/chapter/lemma.md).\n"},
        {"links/roadmap/chapter/other.jsonl": json.dumps(OTHER_ROW) + "\n"},
        {"links/shared.jsonl": json.dumps(SHARED_ROW) + "\n"},
        INHERITING,
    ],
    ids=["note", "node-id-note", "annotation", "shared", "inherited"],
)
def test_a_claim_on_an_article_whose_files_the_move_rewrites_refuses_it(tmp_path: Path, files: dict[str, str]) -> None:
    # Its page stays as it is; its implementation note, an annotation file of its, or a folder default its annotation
    # inherits names the lemma.
    blueprint = _vault(tmp_path, {**ANOTHER, **files}, annotated=tuple(ANOTHER))
    claims = _claims(tmp_path, {"af_0123456789abcdef01234567": PR})

    assert _refused(blueprint, "roadmap/chapter/lemma.md", "roadmap/chapter/l.md", claims=claims) == [
        f"af_0123456789abcdef01234567: {CLAIMED}{HINT}"
    ]


def test_an_unreadable_claims_file_is_skipped_and_an_old_one_used_with_a_warning(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    blueprint = _vault(tmp_path)
    old, new = str(blueprint / "roadmap/chapter/lemma.md"), str(blueprint / "roadmap/chapter/l.md")
    # An old file is read all the same: its claims refuse, saying how old it is.
    stale = _claims(tmp_path, {"chapter/result": PR}, age=timedelta(hours=2))
    old_file = "claims-public.json.gz is 120 min old: claims may have changed"
    assert _refused(blueprint, "roadmap/chapter/lemma.md", "roadmap/chapter/l.md", claims=stale) == [
        f"chapter/result: {CLAIMED}{HINT}",
        old_file,
    ]
    plan = _plan(blueprint, "roadmap/chapter/lemma.md", "roadmap/chapter/l.md", claims=stale, allow_claimed=True)
    assert old_file in plan.warnings

    # One nested too deep to decode, one of another schema, or none at all: the move goes on unchecked, saying so.
    for data in (b"[" * 100_000, b'{"schema": "atlas-public-claims/v2"}'):
        (Path(stale) / "claims-public.json.gz").write_bytes(data)
        assert main(["move", str(blueprint), old, new, "--dry-run", "--claims", stale]) == 0
        printed = capsys.readouterr()
        assert f"warning: no claims-public.json.gz read from {stale}, so claims were not checked: " in printed.err
        assert printed.out.endswith("claims: not checked\n")
    missing = str(tmp_path / "missing")
    assert main(["move", str(blueprint), old, new, "--claims", missing]) == 0
    printed = capsys.readouterr()
    assert f"warning: no claims-public.json.gz read from {missing}, so claims were not checked: " in printed.err
    assert (blueprint / "roadmap/chapter/l.md").is_file()


def test_claims_are_read_by_default_from_the_branch_public_claims(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    blueprint = _vault(tmp_path)
    data = (Path(_claims(tmp_path, {"chapter/result": PR})) / "claims-public.json.gz").read_bytes()
    asked: list[str] = []
    monkeypatch.setattr(move.urllib.request, "urlopen", lambda url, timeout: asked.append(url) or io.BytesIO(data))
    old, new = str(blueprint / "roadmap/chapter/lemma.md"), str(blueprint / "roadmap/chapter/l.md")

    assert main(["move", str(blueprint), old, new]) == 2
    assert asked == [
        "https://raw.githubusercontent.com/facebookresearch/atlas-lean/public-claims/claims-public.json.gz"
    ]
    assert capsys.readouterr().err == f"error: chapter/result: {CLAIMED}{HINT}\n"


def test_move_on_the_command_line(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    blueprint = _vault(tmp_path)
    before = _bytes(blueprint)
    old, new = str(blueprint / "roadmap/chapter/lemma.md"), str(blueprint / "roadmap/chapter/l.md")
    claims = ("--claims", _claims(tmp_path, {}))

    assert main(["move", str(blueprint), old, new, *claims, "--dry-run", "--json"]) == 0
    printed = json.loads(capsys.readouterr().out)
    assert printed["schema"] == "autoform-move-plan/v1"
    assert printed["dry_run"] is True
    assert printed["node_ids"] == [{"from": "chapter/lemma", "to": "chapter/l"}]
    assert printed["renamed"] == [{"from": "roadmap/chapter/lemma.md", "to": "roadmap/chapter/l.md"}]
    assert printed["claims"] == "checked"
    assert _bytes(blueprint) == before

    assert main(["move", str(blueprint), old, new, *claims]) == 0
    assert capsys.readouterr().out.startswith("moved roadmap/chapter/lemma.md to roadmap/chapter/l.md\n")
    assert main(["move", str(blueprint), old, new, *claims]) == 2
    assert f"error: {new}: exists\n" in capsys.readouterr().err


def test_an_interrupted_move_on_the_command_line_exits_130(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    blueprint = _vault(tmp_path)
    before = _bytes(blueprint)
    Faults(monkeypatch).at("move read-back", raises=KeyboardInterrupt)

    old, new = str(blueprint / "roadmap/chapter/lemma.md"), str(blueprint / "roadmap/chapter/l.md")
    assert main(["move", str(blueprint), old, new, "--claims", _claims(tmp_path, {})]) == 130
    assert capsys.readouterr().err.endswith("error: nothing moved\n")
    assert _bytes(blueprint) == before


def test_a_move_interrupted_removing_the_folders_it_emptied_stands(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    blueprint = _vault(tmp_path)
    Faults(monkeypatch).at("move emptied folders", raises=KeyboardInterrupt)

    old, new = str(blueprint / "roadmap/chapter/lemma.md"), str(blueprint / "roadmap/chapter/l.md")
    assert main(["move", str(blueprint), old, new, "--claims", _claims(tmp_path, {})]) == 130
    printed = capsys.readouterr()
    assert printed.out.startswith("moved roadmap/chapter/lemma.md to roadmap/chapter/l.md\n")
    assert printed.err.endswith("error: interrupted while removing the folders the move emptied; some may remain\n")
    assert (blueprint / "roadmap/chapter/l.md").is_file()


def test_a_blueprint_that_cannot_be_examined_is_unreadable_on_every_python(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    # From Python 3.14, is_dir() gives False for a path it cannot examine, which said the blueprint did not
    # exist. Before 3.14 it raised out of `move` with a traceback.
    blueprint = _vault(tmp_path)
    unexaminable(monkeypatch, blueprint)

    with pytest.raises(MoveError) as caught:
        _plan(blueprint, "roadmap/chapter/lemma.md", "roadmap/chapter/l.md")

    (issue,) = caught.value.issues
    assert issue == f"cannot read blueprint directory {blueprint}: {os.strerror(errno.EACCES)}"


def test_a_chapter_readme_that_cannot_be_examined_is_unreadable_on_every_python(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    # As above for the target chapter's README.md, checked before the graph loads, as in a blueprint that may be
    # listed but not searched: 3.14 said the chapter had none.
    blueprint = _vault(tmp_path)
    unexaminable(monkeypatch, blueprint / "roadmap" / "chapter" / "README.md")

    assert _refused(blueprint, "roadmap/chapter/lemma.md", "roadmap/chapter/l.md") == [
        f"{blueprint / 'roadmap/chapter/l.md'}: cannot read roadmap/chapter/README.md: {os.strerror(errno.EACCES)}"
    ]


@pytest.mark.parametrize("follow_symlinks", [None, False], ids=["entry", "entry-not-followed"])
@pytest.mark.parametrize(
    ("entry", "moved"),
    [
        (".implementation-notes/chapter/lemma.md", FOLDER_MOVE),
        ("readbacks/chapter/lemma/Project.lemma.md", ("roadmap/chapter/lemma.md", "roadmap/lemma.md")),
    ],
    ids=["in-a-folder-of-notes", "a-card"],
)
def test_a_note_or_card_that_cannot_be_examined_is_unreadable_on_every_python(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    entry: str,
    moved: tuple[str, str],
    follow_symlinks: bool | None,
) -> None:
    # As in a folder that may be listed but not searched. From Python 3.14, is_symlink(), is_dir() and is_file() give
    # False for such an entry, so move called it not a regular file or folder, or carried it unexamined; before 3.14
    # they raised out of move.
    blueprint = _vault(
        tmp_path, {".implementation-notes/chapter/lemma.md": NOTE, "readbacks/chapter/lemma/Project.lemma.md": CARD}
    )
    unexaminable(monkeypatch, blueprint / entry, follow_symlinks=follow_symlinks)

    assert _refused(blueprint, *moved) == [f"{entry}: cannot be read: {os.strerror(errno.EACCES)}"]
