"""The warning release before 0.9.0 reads an article's links as the site does: check and audit warn, beside today's
reader, wherever that would change an outcome, and the graph stays as it is. One test for each kind of warning, then
the two cuts that keep reading as the site does cheap: pages that hold no link are not converted, and code is not
highlighted.
"""

from __future__ import annotations

from pathlib import Path

import pytest
from pymdownx.highlight import HighlightExtension

from autoform_cli import markdown as markdown_module
from autoform_cli.__main__ import main
from autoform_cli.audit import audit_blueprint
from autoform_cli.graph import load_graph
from autoform_cli.markdown import SiteLink, _link_converter, markdown_links, render_html, site_converter, site_links
from autoform_cli.site_reading import _Change, _paired, _target_changes
from tests.blueprint_fixture import _ensure_chapter
from tests.facts_fixture import write_annotated
from tests.test_markdown import LINK_CORPUS, LINK_DESTINATIONS

STOPS = "write it as a link the page shows, or delete it"


def _article(blueprint: Path, relative: str, body: str) -> None:
    _ensure_chapter(blueprint, relative)
    write_annotated(blueprint / "roadmap" / relative, f"---\n---\n{body}")


def _vault(tmp_path: Path, top: str, **others: str) -> Path:
    """A blueprint whose article ``top`` is ``# Top`` and *top*, from line 5, beside ``base`` and ``lemma``."""

    blueprint = tmp_path / "blueprint"
    for name, body in {"base": "# Base\n", "lemma": "# Lemma\n", **others}.items():
        _article(blueprint, f"{name}.md", body)
    _article(blueprint, "top.md", f"# Top\n\n{top}")
    return blueprint


def _warnings(blueprint: Path) -> list[str]:
    """The site-reading warnings, as check prints them; reading them leaves the graph as it is."""

    graph = load_graph(blueprint, site_reading=True)
    plain = load_graph(blueprint)
    assert (graph.nodes, graph.warnings, plain.site_reading_warnings) == (plain.nodes, plain.warnings, ())
    return [f"{node_id}: {warning}" for node_id, warning in graph.site_reading_warnings]


# One warning for each link.


def test_a_link_the_page_shows_as_code_warns_that_it_stops_counting(tmp_path: Path) -> None:
    blueprint = _vault(tmp_path, "## Depends on\n\n- `see [Base](base.md) and\n  more`\n")

    assert _warnings(blueprint) == [
        f"top: line 7: the site shows no link here, so from 0.9.0 'base.md' stops counting under '## Depends on'; {STOPS}"
    ]
    assert load_graph(blueprint).nodes["top"].dependencies == ("base",)


@pytest.mark.parametrize("element", ["textarea", "xmp"])
def test_a_link_in_a_raw_text_element_is_none_and_warns_that_it_stops_counting(tmp_path: Path, element: str) -> None:
    # The converter writes the <a>, but a browser shows what follows <textarea> or <xmp> as text.
    written = f"A <{element}>\n\n[Base](base.md)\n\n</{element}>\n\n[Lemma](lemma.md)\n"
    blueprint = _vault(tmp_path, f"## Depends on\n\n{written}")

    assert _warnings(blueprint) == [
        f"top: line 9: the site shows no link here, so from 0.9.0 'base.md' stops counting under '## Depends on'; {STOPS}"
    ]
    assert [link.href for link in site_links(f"# Top\n\n{written}")] == ["lemma.md"]


def test_a_dependency_only_the_site_shows_warns_that_it_will_count(tmp_path: Path) -> None:
    blueprint = _vault(tmp_path, "## Depends on\n\n- See [base].\n- [base]: base.md\n")

    assert _warnings(blueprint) == [
        "top: line 7: the site shows a link to 'base.md' under '## Depends on' that autoform does not read; from 0.9.0 "
        "it counts as a dependency"
    ]
    assert load_graph(blueprint).nodes["top"].dependencies == ()


@pytest.mark.parametrize(
    ("target", "problem"),
    [
        ("missing.md", "dependency target does not exist"),
        ("top.md", "dependency on itself"),
        ("cycle.md", "dependency cycle: top -> cycle -> top"),
        ("<https://example.org/x>", "dependency target must be a relative Markdown path"),
    ],
    ids=["missing", "itself", "cycle", "autolink"],
)
def test_a_dependency_only_the_site_shows_that_would_refuse_warns_that_it_will_be_an_error(
    tmp_path: Path, target: str, problem: str
) -> None:
    cycle = "# Cycle\n\n## Depends on\n\n[Top](top.md)\n"
    if target.startswith("<"):
        blueprint, href, line = _vault(tmp_path, f"## Depends on\n\n{target}\n", cycle=cycle), target[1:-1], 7
    else:
        blueprint, href, line = (
            _vault(tmp_path, f"## Depends on\n\n- See [x].\n- [x]: {target}\n", cycle=cycle),
            target,
            7,
        )

    assert _warnings(blueprint) == [
        f"top: line {line}: the site shows a link to {href!r} under '## Depends on' that autoform does not read; "
        f"from 0.9.0 it is an error: {problem}"
    ]


def test_a_wrapped_link_autoform_warns_about_today_gets_no_second_warning(tmp_path: Path) -> None:
    # #325's warning stands for it; the flip makes it the plain error, as suite.md's class (c).
    blueprint = _vault(
        tmp_path, "## Depends on\n\n- [Base\n  theorem](missing.md)\n\n## Sources\n\n- [A\n  paper](missing.md)\n"
    )

    assert _warnings(blueprint) == []
    assert load_graph(blueprint).warnings == ("top: dependency target does not exist: 'missing.md'; not counted",)


def test_an_address_the_site_reads_whole_warns_where_today_s_reading_fails(tmp_path: Path) -> None:
    blueprint = _vault(tmp_path, "## Sources\n\n- [Note](../notes/a_(b).md)\n- [Paper](https://x.org/a_(b))\n")
    (blueprint / "notes").mkdir()
    (blueprint / "notes" / "a_(b).md").write_text("# Note\n", encoding="utf-8")

    # Today's reader cuts both at the parenthesis; only the local one is judged, and only today.
    assert _warnings(blueprint) == [
        "top: line 7: the site links '../notes/a_(b).md', autoform reads '../notes/a_(b'; from 0.9.0 autoform reads it "
        "as the site does"
    ]


@pytest.mark.parametrize(
    "written",
    ["See \\![a](missing.md#a(b))", "See [1] [](missing.md#a(b))", "`<!--` <!-- c --> [a](missing.md#a(b))"],
    ids=["escaped-bang", "empty-text", "comment"],
)
def test_a_sources_link_read_otherwise_past_an_escaped_bang_an_empty_text_or_a_comment_warns_once(
    tmp_path: Path, written: str
) -> None:
    assert _warnings(_vault(tmp_path, f"## Sources\n\n{written}\n")) == [
        "top: line 7: the site links 'missing.md#a(b)', autoform reads 'missing.md#a(b'; from 0.9.0 autoform reads it "
        "as the site does, and it is an error: source link does not resolve to a file"
    ]


def test_a_sources_link_only_the_site_shows_warns_only_where_check_or_audit_judges_it(tmp_path: Path) -> None:
    sources = "## Sources\n\n- See [p].\n- [p]: missing.md\n- <a@b.org>\n- <https://example.org/y>\n"
    blueprint = _vault(tmp_path, sources)

    # The autolink to an external source counts from 0.9.0, and neither check nor audit judges it.
    assert _warnings(blueprint) == [
        "top: line 7: the site shows a link to 'missing.md' under '## Sources' that autoform does not read; from "
        "0.9.0 it is an error: source link does not resolve to a file",
        "top: line 9: the site shows a link to 'mailto:a@b.org' under '## Sources' that autoform does not read; from "
        "0.9.0 audit reports it: source link uses unsupported scheme",
    ]


def test_an_informal_link_only_the_site_shows_warns_that_it_will_count_or_warn(tmp_path: Path) -> None:
    blueprint = _vault(tmp_path, "## Informally uses\n\n- See [b] and [m].\n- [b]: base.md\n- [m]: missing.md\n")

    assert _warnings(blueprint) == [
        "top: line 7: the site shows a link to 'base.md' under '## Informally uses' that autoform does not read; from "
        "0.9.0 it counts as an informal use",
        "top: line 7: the site shows a link to 'missing.md' under '## Informally uses' that autoform does not read; "
        "from 0.9.0 check warns: informal target does not exist",
    ]


def test_a_link_into_an_unpublished_folder_only_the_site_shows_warns_that_it_will_be_an_error(tmp_path: Path) -> None:
    blueprint = _vault(tmp_path, "See [x].\n\n- [x]: hidden/x.md\n")
    _article(blueprint, "hidden/x.md", "# X\n")
    write_annotated(blueprint / "roadmap" / "hidden" / "README.md", "---\npublished: false\n---\n# Hidden\n")

    assert _warnings(blueprint) == [
        "top: line 5: the site shows a link to 'hidden/x.md' that autoform does not read; from 0.9.0 it is an error: "
        "links to 'hidden/x.md', in an unpublished folder render omits"
    ]


def test_an_informal_link_into_an_unpublished_folder_only_the_site_shows_warns_once_that_it_will_be_an_error(
    tmp_path: Path,
) -> None:
    blueprint = _vault(tmp_path, "## Informally uses\n\n- See [x].\n- [x]: hidden/x.md\n")
    _article(blueprint, "hidden/x.md", "# X\n")
    write_annotated(blueprint / "roadmap" / "hidden" / "README.md", "---\npublished: false\n---\n# Hidden\n")

    assert _warnings(blueprint) == [
        "top: line 7: the site shows a link to 'hidden/x.md' under '## Informally uses' that autoform does not read; "
        "from 0.9.0 it is an error: links to 'hidden/x.md', in an unpublished folder render omits"
    ]


@pytest.mark.parametrize("target", ["hidden/missing.md", "hidden/data.txt"], ids=["missing", "not-an-article"])
def test_an_informal_link_into_an_unpublished_folder_to_no_article_warns_that_it_will_be_an_error(
    tmp_path: Path, target: str
) -> None:
    # The unpublished-folder check reads the path a link spells; its error outweighs the informal target's warning.
    blueprint = _vault(tmp_path, f"## Informally uses\n\n- See [x].\n- [x]: {target}\n")
    write_annotated(blueprint / "roadmap" / "hidden" / "README.md", "---\npublished: false\n---\n# Hidden\n")
    (blueprint / "roadmap" / "hidden" / "data.txt").write_text("data\n", encoding="utf-8")

    assert _warnings(blueprint) == [
        f"top: line 7: the site shows a link to {target!r} under '## Informally uses' that autoform does not read; "
        f"from 0.9.0 it is an error: links to {target!r}, in an unpublished folder render omits"
    ]


def test_an_informal_link_into_an_unpublished_folder_both_readers_show_warns_nothing_new(tmp_path: Path) -> None:
    # #325's warning stands for the wrapped link; the wrapped dependency above only makes the page differ.
    top = "## Depends on\n\n- [Base\n  theorem](base.md)\n\n## Informally uses\n\n- [Hidden\n  lemma](hidden/x.md)\n"
    blueprint = _vault(tmp_path, top)
    _article(blueprint, "hidden/x.md", "# X\n")
    write_annotated(blueprint / "roadmap" / "hidden" / "README.md", "---\npublished: false\n---\n# Hidden\n")

    assert _warnings(blueprint) == []


def test_a_reference_link_defined_under_a_later_heading_counts_where_the_page_shows_it(tmp_path: Path) -> None:
    # Its definition is under '## Notes'; the page shows the link under '## Depends on', on line 7.
    blueprint = _vault(tmp_path, "## Depends on\n\nSee [base].\n\n## Notes\n\n- [base]: base.md\n")

    assert _warnings(blueprint) == [
        "top: line 7: the site shows a link to 'base.md' under '## Depends on' that autoform does not read; from "
        "0.9.0 it counts as a dependency"
    ]


def test_a_line_where_both_readers_part_on_several_links_pairs_one_and_keeps_the_rest() -> None:
    # Only the two readings of the link that stands at column 2 are one link.
    gone = [_Change("depends on", 7, 2, None, "a.md"), _Change("depends on", 7, 20, None, "b.md")]
    shown = _Change("depends on", 7, 2, "c.md", None)

    assert _paired([*gone, shown]) == [gone[1], _Change("depends on", 7, 2, "c.md", "a.md")]
    judge = lambda target: ("does not resolve", True) if target.startswith("bad") else None  # noqa: E731
    sources = [SiteLink("ok.md", None, "inline", "Sources", 7, 2, None)]
    assert _target_changes("sources", sources, [(7, 2, "bad1.md", False), (7, 20, "bad2.md", False)], judge) == [
        _Change("sources", 7, 2, "ok.md", "bad1.md"),
        _Change("sources", 7, 20, None, "bad2.md"),
    ]


def test_a_coverage_link_only_the_site_shows_warns_in_audit(tmp_path: Path) -> None:
    # The article's link warns in check only.
    blueprint = _vault(tmp_path, "## Depends on\n\n- See [b].\n- [b]: base.md\n")
    (blueprint / "coverage").mkdir()
    (blueprint / "coverage" / "README.md").write_text("# Coverage\n\nSee [m].\n\n- [m]: missing.md\n", encoding="utf-8")

    warnings = [(w.article_path, w.message) for w in audit_blueprint(blueprint).warnings if w.code == "site-reading"]

    assert warnings == [
        (
            "coverage/README.md",
            "line 3: the site shows a link to 'missing.md' that autoform does not read; from 0.9.0 audit reports it: "
            "coverage link does not resolve to a file",
        )
    ]


@pytest.mark.parametrize(
    ("top", "expected"),
    [
        (
            "## Depends on\n\n- See [b] and `[Lemma](lemma.md) and\n  x`\n- [b]: base.md\n",
            [
                "line 7: the site shows a link to 'base.md' under '## Depends on' that autoform does not read; from "
                "0.9.0 it counts as a dependency",
                f"line 7: the site shows no link here, so from 0.9.0 'lemma.md' stops counting under '## Depends on'; "
                f"{STOPS}",
            ],
        ),
        (
            "## Depends on\n\n- See [b] and `[L](lemma.md) and\n  x`\n- [b]: base.md\n\nProof depends on\n---\n\n"
            "[Lemma](lemma.md)\n",
            [
                "line 7: the site shows a link to 'base.md' under '## Depends on' that autoform does not read; from "
                "0.9.0 it counts as a dependency",
                "line 11: the site reads 'Proof depends on' over '---' as a heading and autoform does not; from 0.9.0 "
                "sections follow the site's headings, so the links below it move from '## Depends on' to "
                "'## Proof depends on'",
            ],
        ),
        (
            "## Sources\n\n- See [p] and `[P](missing.md) and\n  x`\n- [p]: base.md\n",
            [
                "line 7: the site shows no link here, so from 0.9.0 'missing.md' stops counting under '## Sources'; "
                f"{STOPS}"
            ],
        ),
        (
            "## Depends on\n\n- See [b] and `[L][l] and\n  x`\n- [b]: base.md\n\n[l]: lemma.md\n",
            [
                "line 7: the site shows a link to 'base.md' under '## Depends on' that autoform does not read; from "
                "0.9.0 it counts as a dependency",
                f"line 7: the site shows no link here, so from 0.9.0 'lemma.md' stops counting under '## Depends on'; "
                f"{STOPS}",
            ],
        ),
        (
            "## Depends on\n\n- See [b] and `[lemma] and\n  x`\n- [b]: base.md\n\n[lemma]: lemma.md\n",
            [
                "line 7: the site shows a link to 'base.md' under '## Depends on' that autoform does not read; from "
                "0.9.0 it counts as a dependency",
                f"line 7: the site shows no link here, so from 0.9.0 'lemma.md' stops counting under '## Depends on'; "
                f"{STOPS}",
            ],
        ),
        (
            "## Depends on\n\n[Base](base.md)\n\n- See [b] and `[L][l] and\n  x`\n- [b]: base.md\n\n[l]: lemma.md\n",
            [
                f"line 9: the site shows no link here, so from 0.9.0 'lemma.md' stops counting under '## Depends on'; "
                f"{STOPS}"
            ],
        ),
        (
            "## Sources\n\n- See [p] and `[P][m] and\n  x`\n- [p]: base.md\n\n[m]: missing.md\n",
            [
                "line 7: the site shows no link here, so from 0.9.0 'missing.md' stops counting under '## Sources'; "
                f"{STOPS}"
            ],
        ),
    ],
    ids=["dependency", "moved", "sources", "code-reference", "code-shortcut", "counted", "sources-reference"],
)
def test_a_reference_link_beside_another_link_the_loader_reads_on_its_line_warns_apart(
    tmp_path: Path, top: str, expected: list[str]
) -> None:
    # The loader reads the code span, the site the item whose definition is in a list: two links, not one read twice.
    assert _warnings(_vault(tmp_path, top)) == [f"top: {warning}" for warning in expected]


def test_a_link_the_readers_spell_otherwise_is_not_another_link_on_its_line(tmp_path: Path) -> None:
    # The loader ends the address at the first ')', the site at the second; both count base. The code span is a link
    # only the loader reads, which stands elsewhere on the line.
    top = "## Depends on\n\nSee [B](base.md#a(b)) and `[L](lemma.md) and\nx`\n"

    assert _warnings(_vault(tmp_path, top)) == [
        f"top: line 7: the site shows no link here, so from 0.9.0 'lemma.md' stops counting under '## Depends on'; {STOPS}"
    ]


def test_both_readers_place_a_link_at_its_bracket_on_the_line_as_written() -> None:
    # Before the loader reads a line it takes quote markers off and cuts comments out; a tab counts as one.
    text = (
        "# T\n\n> - See [A](a.md)\n\nx\t[B](b.md) <!-- c --> [C](c.md)\n\nText <!-- a\nb --> [D](d.md) and [](e.md)\n"
    )

    assert [(link.line, link.column) for link in site_links(text)] == [(3, 8), (5, 2), (5, 23), (8, 6), (8, 20)]
    assert [(line, column) for line, column, _, _ in markdown_links(text)] == [(3, 8), (5, 2), (5, 23), (8, 6), (8, 20)]


def test_both_readers_place_a_link_at_its_bracket_past_an_escaped_bang_an_empty_text_or_a_comment_in_code() -> None:
    # A '[' after an escaped '!' opens a link, a '[]' after '[1] ' an inline link's text, and a '<!--' in a code span
    # is text.
    text = "# T\n\nSee \\![a](a.md) and [1] [](b.md) and `<!--` <!-- c --> [C](c.md)\n"

    assert [(link.line, link.column) for link in site_links(text)] == [(3, 6), (3, 24), (3, 55)]
    assert [(line, column) for line, column, _, _ in markdown_links(text)] == [(3, 6), (3, 24), (3, 55)]


def test_a_link_the_site_reads_as_text_after_a_label_past_a_quote_marker_stops_counting(tmp_path: Path) -> None:
    # The site reads [x][] as a collapsed reference past the quote marker, and (base.md) as text.
    top = "## Depends on\n\n> See [x]\n> [](base.md)\n\n[x]: lemma.md\n"

    assert _warnings(_vault(tmp_path, top)) == [
        f"top: line 8: the site shows no link here, so from 0.9.0 'base.md' stops counting under '## Depends on'; {STOPS}"
    ]


@pytest.mark.parametrize("section", ["Depends on", "Sources"])
def test_an_empty_text_after_a_label_past_a_comment_is_no_link_for_either_reader(tmp_path: Path, section: str) -> None:
    top = f"## {section}\n\nSee [x]<!-- c -->[](missing.md)\n\n[x]: lemma.md\n"

    assert _warnings(_vault(tmp_path, top)) == []


def test_a_reference_link_the_loader_takes_from_another_definition_names_both_targets(tmp_path: Path) -> None:
    # The site takes the later definition, in a list item, to a target the page counts elsewhere too.
    top = "## Depends on\n\nSee [a].\n\n[Base](base.md)\n\n[a]: lemma.md\n\n- [a]: base.md\n"

    assert _warnings(_vault(tmp_path, top)) == [
        "top: line 7: the site links 'base.md', autoform reads 'lemma.md'; from 0.9.0 autoform reads it as the site "
        "does"
    ]


@pytest.mark.parametrize("wrapped", ["[Base\ntheorem](base.md)", "- [Base\n  theorem](base.md)"], ids=["text", "item"])
def test_a_dependency_wrapped_in_one_section_warns_where_only_the_site_shows_it_in_another(
    tmp_path: Path, wrapped: str
) -> None:
    blueprint = _vault(tmp_path, f"## Depends on\n\n{wrapped}\n\n## Proof depends on\n\n- See [b].\n- [b]: base.md\n")

    assert _warnings(blueprint) == [
        "top: line 12: the site shows a link to 'base.md' under '## Proof depends on' that autoform does not read; "
        "from 0.9.0 it counts as a proof dependency"
    ]


def test_an_informal_link_to_a_dependency_warns_nothing(tmp_path: Path) -> None:
    # An article's informal uses leave out its dependencies, on either reading.
    top = "## Depends on\n\n[Base](base.md)\n\n## Informally uses\n\n- See [b].\n- [b]: base.md\n"

    assert _warnings(_vault(tmp_path, top)) == []


@pytest.mark.parametrize("section", ["Depends on", "Proof depends on"], ids=["dependency", "proof"])
def test_an_informal_link_to_a_dependency_under_a_heading_only_autoform_reads_warns_nothing(
    tmp_path: Path, section: str
) -> None:
    # The site reads both links under the dependency's section; neither reader counts base as an informal use.
    top = f"## {section}\n\n[Base](base.md)\n\n  ## Informally uses\n\n[Base](base.md)\n"

    assert _warnings(_vault(tmp_path, top)) == []


def test_a_dependency_the_site_drops_and_shows_as_an_informal_use_warns_that_it_counts_as_one(tmp_path: Path) -> None:
    # Both read the informal link, which today's dependency keeps out of the informal uses.
    top = "## Depends on\n\n- `see [Base](base.md) and\n  more`\n\n## Informally uses\n\n[Base](base.md)\n"
    blueprint = _vault(tmp_path, top)

    assert _warnings(blueprint) == [
        "top: line 7: the site shows no link here, so from 0.9.0 'base.md' stops counting under '## Depends on' and "
        f"counts as an informal use instead; {STOPS}"
    ]
    assert load_graph(blueprint).nodes["top"].informal_dependencies == ()


def test_a_sources_link_into_an_unpublished_folder_only_the_site_shows_warns_once(tmp_path: Path) -> None:
    blueprint = _vault(tmp_path, "## Sources\n\n- See [x].\n- [x]: hidden/missing.md\n")
    write_annotated(blueprint / "roadmap" / "hidden" / "README.md", "---\npublished: false\n---\n# Hidden\n")

    assert _warnings(blueprint) == [
        "top: line 7: the site shows a link to 'hidden/missing.md' under '## Sources' that autoform does not read; "
        "from 0.9.0 it is an error: source link does not resolve to a file"
    ]


@pytest.mark.parametrize(
    "top",
    [
        "## Depends on\n\n[Lemma](lemma.md)\n\nInformally uses\n---\n\n[Hidden\nlemma](hidden/x.md)\n",
        "## Notes\n\nText.\n\nDepends on\n---\n\n[Hidden\nlemma](hidden/x.md)\n",
        "## Informally uses {#iu}\n\n[Hidden\nlemma](hidden/x.md)\n",
        "## Depends on\n\n[Lemma](lemma.md)\n\n   ## Informally uses\n\n[Hidden\nlemma](hidden/x.md)\n",
    ],
    ids=["setext", "untracked", "renamed", "indented"],
)
def test_a_link_today_s_check_names_as_in_an_unpublished_folder_warns_nothing_new(tmp_path: Path, top: str) -> None:
    # Today's unpublished-folder check warns about the wrapped link (#325) in any section; 0.9.0 makes it the error.
    blueprint = _vault(tmp_path, top)
    _article(blueprint, "hidden/x.md", "# X\n")
    write_annotated(blueprint / "roadmap" / "hidden" / "README.md", "---\npublished: false\n---\n# Hidden\n")

    assert _warnings(blueprint) == []
    assert load_graph(blueprint).warnings == ("top: links to 'hidden/x.md', in an unpublished folder render omits",)


@pytest.mark.parametrize(
    ("page", "warning"),
    [
        (
            "# Coverage\n\nSee [m].\n\n[m]: missing.md\n\n- [m]: ../roadmap/base.md\n",
            "line 3: the site links '../roadmap/base.md', autoform reads 'missing.md'; from 0.9.0 autoform reads it as "
            "the site does",
        ),
        (
            "# Coverage\n\n- See [a] and `[M](missing.md) and\n  more`\n- [a]: ../roadmap/base.md\n",
            f"line 3: the site shows no link here, so from 0.9.0 'missing.md' stops counting; {STOPS}",
        ),
        (
            "# Coverage\n\n- See [a] and `[M][m] and\n  more`\n- [a]: ../roadmap/base.md\n\n[m]: missing.md\n",
            f"line 3: the site shows no link here, so from 0.9.0 'missing.md' stops counting; {STOPS}",
        ),
        (
            "# Coverage\n\nSee \\![a](missing.md#a(b))\n",
            "line 3: the site links 'missing.md#a(b)', autoform reads 'missing.md#a(b'; from 0.9.0 autoform reads it as "
            "the site does, and audit reports it: coverage link does not resolve to a file",
        ),
        (
            "# Coverage\n\nSee [1] [](missing.md#a(b))\n",
            "line 3: the site links 'missing.md#a(b)', autoform reads 'missing.md#a(b'; from 0.9.0 autoform reads it as "
            "the site does, and audit reports it: coverage link does not resolve to a file",
        ),
        (
            "# Coverage\n\n`<!--` <!-- c --> [a](missing.md#a(b))\n",
            "line 3: the site links 'missing.md#a(b)', autoform reads 'missing.md#a(b'; from 0.9.0 autoform reads it as "
            "the site does, and audit reports it: coverage link does not resolve to a file",
        ),
    ],
    ids=["two-definitions", "code-beside", "code-beside-reference", "escaped-bang", "empty-text", "comment-in-code"],
)
def test_a_coverage_link_the_site_reads_otherwise_on_a_line_warns_in_audit(
    tmp_path: Path, page: str, warning: str
) -> None:
    blueprint = _vault(tmp_path, "## Depends on\n\n[Base](base.md)\n")
    (blueprint / "coverage").mkdir()
    (blueprint / "coverage" / "README.md").write_text(page, encoding="utf-8")

    warnings = [(w.article_path, w.message) for w in audit_blueprint(blueprint).warnings if w.code == "site-reading"]

    assert warnings == [("coverage/README.md", warning)]


@pytest.mark.parametrize("option", ['title="Top.lean"', 'linenums="1"', 'hl_lines="1"'])
def test_a_fence_with_an_option_hides_no_link(tmp_path: Path, option: str) -> None:
    # Material's code-block options: the site takes the fence, and the sections after it, as written.
    top = f"A sentence.\n\n```lean {option}\ntheorem x : 1 = 1 := rfl\n```\n\n## Depends on\n\n- [Base](base.md)\n\n"
    blueprint = _vault(tmp_path, top + "## Lean\n\n```lean\nexample : True := trivial\n```\n")

    assert _warnings(blueprint) == []


def test_a_page_the_site_s_converter_cannot_read_warns(tmp_path: Path) -> None:
    blueprint = _vault(tmp_path, "## Depends on\n\n" + "- " * 500 + "[Base](base.md)\n")

    [warning] = _warnings(blueprint)

    assert warning.startswith("top: the site's Markdown converter fails on this page: ")
    assert warning.endswith("; from 0.9.0 autoform reads no link on this page")


# One warning for each heading the site reads otherwise, where it moves a link into or out of a section.


@pytest.mark.parametrize(
    ("heading", "written"),
    [("Notes\n---", "'Notes' over '---'"), ("> ## Notes", "'> ## Notes'")],
    ids=["setext", "quoted"],
)
def test_a_heading_only_the_site_reads_warns_once_for_the_links_below_it(
    tmp_path: Path, heading: str, written: str
) -> None:
    top = f"## Depends on\n\n[Base](base.md)\n\n{heading}\n\n[Lemma](lemma.md) and [Lemma again](lemma.md)\n"
    blueprint = _vault(tmp_path, top)

    assert _warnings(blueprint) == [
        f"top: line 9: the site reads {written} as a heading and autoform does not; from 0.9.0 sections follow the "
        "site's headings, so the links below it leave '## Depends on'"
    ]


@pytest.mark.parametrize(
    ("above", "heading", "written"),
    [
        ("[Lemma](lemma.md) &amp; more", "Remarks &amp; more\n---", "'Remarks &amp; more' over '---'"),
        ("[Lemma](lemma.md) <b>x</b>", "Remarks <i>y</i> more\n---", "'Remarks <i>y</i> more' over '---'"),
        ("[Lemma](lemma.md)", "Contact <a@b.org>\n---", "'Contact <a@b.org>' over '---'"),
        ("[Lemma](lemma.md)", "Contact <a[b@c.org>\n---", "'Contact <a[b@c.org>' over '---'"),
    ],
    ids=["entity", "inline-html", "mail-autolink", "mail-autolink-with-a-bracket"],
)
def test_a_heading_holding_an_entity_html_or_a_mail_address_is_named_whatever_comes_before_it(
    tmp_path: Path, above: str, heading: str, written: str
) -> None:
    # The converter numbers an entity or inline HTML across the page; the heading's name is the same read alone.
    top = f"## Depends on\n\n{above}\n\n{heading}\n\n[Base](base.md)\n"

    assert _warnings(_vault(tmp_path, top)) == [
        f"top: line 9: the site reads {written} as a heading and autoform does not; from 0.9.0 sections follow the "
        "site's headings, so the links below it leave '## Depends on'"
    ]


def test_an_indented_heading_only_autoform_reads_warns_once_for_the_links_below_it(tmp_path: Path) -> None:
    blueprint = _vault(tmp_path, "Text.\n\n   ## Depends on\n\n[Base](base.md) and [Lemma](lemma.md)\n")

    assert _warnings(blueprint) == [
        "top: line 7: autoform reads '   ## Depends on' as a heading and the site does not, as it is indented; from "
        "0.9.0 its links stop counting as dependencies"
    ]


def test_an_indented_heading_named_as_the_section_above_it_is_one_only_autoform_reads(tmp_path: Path) -> None:
    # Past the image the indented line has the name of the section the site reads its links under.
    top = "## Depends on\n\n[Lemma](lemma.md)\n\n   ## ![i](i.png) Depends on\n\n[Base](base.md)\n"

    assert _warnings(_vault(tmp_path, top)) == [
        "top: line 9: autoform reads '   ## ![i](i.png) Depends on' as a heading and the site does not, as it is "
        "indented; from 0.9.0 its links count as dependencies"
    ]


def test_a_later_h1_the_site_ends_a_section_at_warns_once_for_the_links_below_it(tmp_path: Path) -> None:
    blueprint = _vault(tmp_path, "## Depends on\n\n[Base](base.md)\n\n# Later\n\n[Lemma](lemma.md)\n")

    assert _warnings(blueprint) == [
        "top: line 9: the site ends the section at the later H1 '# Later' and autoform does not; from 0.9.0 sections "
        "follow the site's headings, so the links below it leave '## Depends on'"
    ]


def test_a_heading_the_site_names_otherwise_warns_once_for_the_links_below_it(tmp_path: Path) -> None:
    blueprint = _vault(tmp_path, "## Depends on {#deps}\n\n[Base](base.md) and [Lemma](lemma.md)\n")

    assert _warnings(blueprint) == [
        "top: line 5: the site names the heading '## Depends on {#deps}' 'Depends on' and autoform 'depends on "
        "{#deps}'; from 0.9.0 sections follow the site's headings, so the links below it count under '## Depends on'"
    ]


@pytest.mark.parametrize(
    ("top", "warning"),
    [
        (
            "Text.\n\n   ## Depends on\n\nSee [base].\n\n[base]: base.md\n",
            "line 7: autoform reads '   ## Depends on' as a heading and the site does not, as it is indented; from "
            "0.9.0 its links stop counting as dependencies",
        ),
        (
            "## Depends on\n\n[Lemma](lemma.md)\n\nNotes\n---\n\nSee [base].\n\n## Sources\n\n[base]: base.md\n",
            "line 9: the site reads 'Notes' over '---' as a heading and autoform does not; from 0.9.0 sections follow "
            "the site's headings, so the links below it leave '## Depends on'",
        ),
    ],
    ids=["indented", "setext"],
)
def test_a_reference_link_a_heading_moves_warns_once_for_the_heading(tmp_path: Path, top: str, warning: str) -> None:
    # Both readers place it where the page shows it, not at its definition: below, under '## Sources' in the setext
    # case.
    assert _warnings(_vault(tmp_path, top)) == [f"top: {warning}"]


@pytest.mark.parametrize(
    ("top", "warning"),
    [
        (
            "## Depends on\n\n[Lemma](lemma.md)\n\nProof depends on\n---\n\nSee [base].\n\n[base]: base.md\n",
            "line 9: the site reads 'Proof depends on' over '---' as a heading and autoform does not; from 0.9.0 "
            "sections follow the site's headings, so the links below it move from '## Depends on' to "
            "'## Proof depends on'",
        ),
        (
            "## Depends on\n\n[Lemma](lemma.md)\n\nInformally uses\n---\n\nSee [base].\n\n[base]: base.md\n",
            "line 9: the site reads 'Informally uses' over '---' as a heading and autoform does not; from 0.9.0 "
            "sections follow the site's headings, so the links below it move from '## Depends on' to "
            "'## Informally uses'",
        ),
        (
            "## Proof depends on\n\n[Lemma](lemma.md)\n\n   ## Depends on\n\nSee [base].\n\n[base]: base.md\n",
            "line 9: autoform reads '   ## Depends on' as a heading and the site does not, as it is indented; from "
            "0.9.0 its links count as proof dependencies, not dependencies",
        ),
        (
            "## Depends on\n\n[Lemma](lemma.md)\n\n   ## Informally uses\n\nSee [base].\n\n[base]: base.md\n",
            "line 9: autoform reads '   ## Informally uses' as a heading and the site does not, as it is indented; "
            "from 0.9.0 its links count as dependencies, not informal uses",
        ),
        (
            "By [base].\n\n## Depends on\n\n[Lemma](lemma.md)\n\nProof depends on\n---\n\nSee [base].\n\n"
            "[base]: base.md\n",
            "line 11: the site reads 'Proof depends on' over '---' as a heading and autoform does not; from 0.9.0 "
            "sections follow the site's headings, so the links below it move from '## Depends on' to "
            "'## Proof depends on'",
        ),
        (
            "## Depends on\n\nSee [base].\n\nProof depends on\n---\n\nAlso [base].\n\n[base]: base.md\n",
            "line 9: the site reads 'Proof depends on' over '---' as a heading and autoform does not; from 0.9.0 "
            "sections follow the site's headings, so the links below it move from '## Depends on' to "
            "'## Proof depends on'",
        ),
        (
            "## Depends on\n\n[Lemma](lemma.md)\n\nProof depends on\n---\n\nSee [the base\ntheorem][base].\n\n"
            "[base]: base.md\n",
            "line 9: the site reads 'Proof depends on' over '---' as a heading and autoform does not; from 0.9.0 "
            "sections follow the site's headings, so the links below it move from '## Depends on' to "
            "'## Proof depends on'",
        ),
    ],
    ids=["setext", "setext-informal", "indented", "indented-informal", "used-before", "kept-above", "wrapped"],
)
def test_a_reference_link_a_heading_moves_between_sections_warns_once_for_the_heading(
    tmp_path: Path, top: str, warning: str
) -> None:
    assert _warnings(_vault(tmp_path, top)) == [f"top: {warning}"]


@pytest.mark.parametrize(
    ("top", "warning"),
    [
        (
            "## Depends on\n\n- `see [Base](base.md) and\n  more`\n\n## Proof depends on\n\n- [Base][b]\n\n[b]: base.md\n",
            f"line 7: the site shows no link here, so from 0.9.0 'base.md' stops counting under '## Depends on'; {STOPS}",
        ),
        (
            "By [the base theorem][base].\n\n[base]: base.md\n\n## Depends on\n\n[Lemma](lemma.md)\n\nNotes\n---\n\n"
            "[Base](base.md)\n",
            "line 13: the site reads 'Notes' over '---' as a heading and autoform does not; from 0.9.0 sections "
            "follow the site's headings, so the links below it leave '## Depends on'",
        ),
        (
            "This builds on [base].\n\n## Depends on\n\n[Lemma](lemma.md)\n\nRemarks\n---\n\n[Base](base.md)\n\n"
            "## Notes\n\n[base]: base.md\n",
            "line 11: the site reads 'Remarks' over '---' as a heading and autoform does not; from 0.9.0 sections "
            "follow the site's headings, so the links below it leave '## Depends on'",
        ),
    ],
    ids=["code", "setext", "setext-defined-below"],
)
def test_a_reference_link_to_the_same_target_elsewhere_names_no_other_cause(
    tmp_path: Path, top: str, warning: str
) -> None:
    assert _warnings(_vault(tmp_path, top)) == [f"top: {warning}"]


def test_a_link_a_heading_moves_pairs_only_with_the_site_s_link_where_it_stands(tmp_path: Path) -> None:
    # base.md on line 7 names the same article and moves too, under the indented heading, but it is another link.
    top = "  ## Sources\n\n[B](base.md)\n\nNotes\n---\n\n[X](base.md#x)\n\n## Sources\n\n[C](base.md)\n"

    assert _warnings(_vault(tmp_path, top)) == [
        "top: line 9: the site reads 'Notes' over '---' as a heading and autoform does not; from 0.9.0 sections follow "
        "the site's headings, so the links below it leave '## Sources'"
    ]


@pytest.mark.parametrize(
    "top",
    [
        "## Depends on\n\n[Lemma](lemma.md)\n\nProof depends on\n---\n\nSee \\![X](base.md) now\n",
        "## Depends on\n\n[Lemma](lemma.md)\n\nProof depends on\n---\n\nSee [1] [](base.md) now\n",
        "## Depends on\n\n[Lemma](lemma.md)\n\nProof depends on\n---\n\nSee [1]\n[](base.md) now\n",
        "## Depends on\n\n[Lemma](lemma.md)\n\nProof depends on\n---\n\n`<!--` x <!-- c --> [B](base.md)\n",
        "## Depends on\n\n[Lemma](lemma.md)\n\nProof depends on\n---\n\n[X](base.md#a(b))\n",
        "## Depends on\n\n[Base](base.md)\n\nProof depends on\n---\n\n- See [X][l] and [L](lemma.md)\n- [l]: lemma.md\n",
    ],
    ids=[
        "escaped-bang",
        "empty-text",
        "empty-text-next-line",
        "comment-in-code",
        "spelled-otherwise",
        "site-first",
    ],
)
def test_a_link_a_heading_moves_pairs_by_where_it_stands_and_warns_once_for_the_heading(
    tmp_path: Path, top: str
) -> None:
    # Both readers read the moved link at its '[', the loader's address cut at the first ')' in one case; in the last,
    # a link only the site reads, to the same target, stands before it on its line.
    assert _warnings(_vault(tmp_path, top)) == [
        "top: line 9: the site reads 'Proof depends on' over '---' as a heading and autoform does not; from 0.9.0 "
        "sections follow the site's headings, so the links below it move from '## Depends on' to '## Proof depends on'"
    ]


def test_links_only_one_reader_reads_name_no_heading_even_under_one_it_reads_otherwise(tmp_path: Path) -> None:
    # The loader reads base.md only in the code span; the site, only in the item whose definition is in a list.
    top = (
        "## Depends on\n\n- `see [Base](base.md) and\n  more`\n\nProof depends on\n---\n\n- See [b].\n- [b]: base.md\n"
    )

    assert _warnings(_vault(tmp_path, top)) == [
        f"top: line 7: the site shows no link here, so from 0.9.0 'base.md' stops counting under '## Depends on'; {STOPS}",
        "top: line 13: the site shows a link to 'base.md' under '## Proof depends on' that autoform does not read; "
        "from 0.9.0 it counts as a proof dependency",
    ]


def test_a_heading_the_site_names_otherwise_warns_once_for_a_reference_link_below_it(tmp_path: Path) -> None:
    blueprint = _vault(tmp_path, "## Depends on {#deps}\n\n[Lemma](lemma.md) and [base].\n\n[base]: base.md\n")

    assert _warnings(blueprint) == [
        "top: line 5: the site names the heading '## Depends on {#deps}' 'Depends on' and autoform 'depends on "
        "{#deps}'; from 0.9.0 sections follow the site's headings, so the links below it count under '## Depends on'"
    ]


@pytest.mark.parametrize(
    ("top", "written"),
    [
        (
            "## Depends on\n\n[Lemma](lemma.md)\n\nSee [base]\n---\n\n[base]: base.md\n",
            "line 9: the site reads 'See [base]' over '---'",
        ),
        (
            "## Depends on\n\n[Lemma](lemma.md)\n\nSee [Base](base.md)\n===\n",
            "line 9: the site reads 'See [Base](base.md)' over '==='",
        ),
        (
            "## Depends on\n\n[Lemma](lemma.md)\n\n> ## About [base]\n\n[base]: base.md\n",
            "line 9: the site reads '> ## About [base]'",
        ),
        (
            "## Depends on\n\nSee [Base](base.md) for the setup.\n---\n\n## Proof depends on\n\n[Lemma](lemma.md)\n",
            "line 7: the site reads 'See [Base](base.md) for the setup.' over '---'",
        ),
        (
            "## Depends on\n\n[Lemma](lemma.md)\n\nSee [Base](base.md)\n---\n\n[C](c.md)\n",
            "line 9: the site reads 'See [Base](base.md)' over '---'",
        ),
    ],
    ids=["setext-reference", "setext-h1", "quoted", "holding-text", "links-below"],
)
def test_a_heading_holding_a_link_is_named_for_it_and_the_links_below(tmp_path: Path, top: str, written: str) -> None:
    # A rule typed straight under a line that holds a link makes that line a heading the site reads.
    assert _warnings(_vault(tmp_path, top, c="# C\n")) == [
        f"top: {written} as a heading and autoform does not; from 0.9.0 sections follow the site's headings, so the "
        "links below it leave '## Depends on'"
    ]


@pytest.mark.parametrize(
    ("comment", "heading", "written"),
    [
        ("<!--\n" + "a line\n" * 8 + "-->\n", "Notes\n---", "line 20: the site reads 'Notes' over '---'"),
        ("<!-- a note\nover two lines -->", "Notes\n---", "line 11: the site reads 'Notes' over '---'"),
        ("<!--\na line\n-->\n", "> ## Notes", "line 13: the site reads '> ## Notes'"),
    ],
    ids=["long", "joining", "quoted"],
)
def test_a_heading_below_a_comment_over_several_lines_is_named(
    tmp_path: Path, comment: str, heading: str, written: str
) -> None:
    # The site drops the comment with its line breaks; the heading keeps its own line.
    top = f"## Depends on\n\n[Lemma](lemma.md)\n\n{comment}\n{heading}\n\n[Base](base.md)\n"

    assert _warnings(_vault(tmp_path, top)) == [
        f"top: {written} as a heading and autoform does not; from 0.9.0 sections follow the site's headings, so the "
        "links below it leave '## Depends on'"
    ]


@pytest.mark.parametrize(
    ("heading", "code", "written"),
    [
        ("Appendix\n===", "```python\n# setup\n```", "'Appendix' over '==='"),
        ("Appendix\n===", "    # indented code", "'Appendix' over '==='"),
        ("Notes\n---", "```\nNotes\n```", "'Notes' over '---'"),
        ("> ## Notes", "```\n## Notes\n```", "'> ## Notes'"),
    ],
    ids=["fenced", "indented", "setext-name", "quoted-name"],
)
def test_a_line_of_code_is_never_named_as_the_heading(tmp_path: Path, heading: str, code: str, written: str) -> None:
    top = f"## Depends on\n\n[Lemma](lemma.md)\n\n{heading}\n\n{code}\n\n[Base](base.md)\n"

    assert _warnings(_vault(tmp_path, top)) == [
        f"top: line 9: the site reads {written} as a heading and autoform does not; from 0.9.0 sections follow the "
        "site's headings, so the links below it leave '## Depends on'"
    ]


@pytest.mark.parametrize(
    ("item", "effect"),
    [
        ("- ## Proof depends on", "move from '## Depends on' to '## Proof depends on'"),
        ("* ## Notes", "leave '## Depends on'"),
        ("1. ## Informally uses", "move from '## Depends on' to '## Informally uses'"),
    ],
    ids=["proof", "untracked", "informal"],
)
def test_a_heading_in_a_list_item_is_named(tmp_path: Path, item: str, effect: str) -> None:
    indent = " " * (len(item.split()[0]) + 1)
    top = f"## Depends on\n\n[Lemma](lemma.md)\n\n{item}\n\n{indent}See [base] and [C](c.md).\n\n[base]: base.md\n"

    assert _warnings(_vault(tmp_path, top, c="# C\n")) == [
        f"top: line 9: the site reads '{item}' as a heading and autoform does not; from 0.9.0 sections follow the "
        f"site's headings, so the links below it {effect}"
    ]


@pytest.mark.parametrize(
    ("heading", "written", "effect"),
    [
        ("Proof depends on #\n---", "'Proof depends on #' over '---'", "leave '## Depends on'"),
        ("Informally uses \\#\n---", "'Informally uses \\#' over '---'", "leave '## Depends on'"),
        ("- # Mid", "'- # Mid'", "leave '## Depends on'"),
        ("- > ## Proof depends on", "'- > ## Proof depends on'", "move from '## Depends on' to '## Proof depends on'"),
        ("We use \\(n \\ge 1\\) here.\n---", "'We use \\(n \\ge 1\\) here.' over '---'", "leave '## Depends on'"),
        ("Remarks for $n \\ge 1$\n---", "'Remarks for $n \\ge 1$' over '---'", "leave '## Depends on'"),
        ("Remarks `\\\\`\n---", "'Remarks `\\\\`' over '---'", "leave '## Depends on'"),
        ("> ## Remarks \\##", "'> ## Remarks \\##'", "leave '## Depends on'"),
        (
            "[Proof depends on](lemma.md#a( 'b' ))\n---",
            "'[Proof depends on](lemma.md#a( 'b' ))' over '---'",
            "leave '## Depends on'",
        ),
        ("Remarks \x021114112\x03\n---", "'Remarks \x021114112\x03' over '---'", "leave '## Depends on'"),
    ],
    ids=[
        "setext-hashes",
        "setext-escape",
        "h1-in-item",
        "quote-in-item",
        "setext-math",
        "setext-dollar-math",
        "setext-code",
        "quoted-closing-hashes",
        "setext-title-in-parentheses",
        "setext-control-characters",
    ],
)
def test_a_heading_only_the_site_reads_is_named_past_hashes_and_list_markers(
    tmp_path: Path, heading: str, written: str, effect: str
) -> None:
    # A setext heading keeps the '#'s it ends with; the site reads an escape in it as the character, but not in math
    # or code, and leaves out control characters. An item can hold an H1, or a quote holding a heading.
    top = f"## Depends on\n\n[Lemma](lemma.md)\n\n{heading}\n\n[Base](base.md)\n"

    assert _warnings(_vault(tmp_path, top)) == [
        f"top: line 9: the site reads {written} as a heading and autoform does not; from 0.9.0 sections follow the "
        f"site's headings, so the links below it {effect}"
    ]


@pytest.mark.parametrize(
    ("top", "line", "written", "name"),
    [
        (
            "## Depends on\n\n[Lemma](lemma.md)\n\n## **Proof depends on**\n\n",
            9,
            "## **Proof depends on**",
            "Proof depends on",
        ),
        ("## `Depends on`\n\n", 5, "## `Depends on`", "Depends on"),
        ("## _Informally uses_\n\n", 5, "## _Informally uses_", "Informally uses"),
        ("## [Depends on](lemma.md)\n\n", 5, "## [Depends on](lemma.md)", "Depends on"),
        (
            "## Depends on\n\n[Lemma](lemma.md)\n\n## ![i](i.png) Proof depends on\n\n",
            9,
            "## ![i](i.png) Proof depends on",
            "Proof depends on",
        ),
        ("## [Depends on](lemma.md#a(b))\n\n", 5, "## [Depends on](lemma.md#a(b))", "Depends on"),
        ('## [Depends on](lemma.md "a (b)")\n\n', 5, '## [Depends on](lemma.md "a (b)")', "Depends on"),
        ("## [Depends on](<lemma.md#a(b>)\n\n", 5, "## [Depends on](<lemma.md#a(b>)", "Depends on"),
        ("## [Depends on](lemma.md#a\\(b)\n\n", 5, "## [Depends on](lemma.md#a\\(b)", "Depends on"),
        ('## [Depends on](lemma.md "a)")\n\n', 5, '## [Depends on](lemma.md "a)")', "Depends on"),
        ("## [Depends on](lemma.md#a(b(c(d))))\n\n", 5, "## [Depends on](lemma.md#a(b(c(d))))", "Depends on"),
        (
            "## [Depends](lemma.md#it's) [on](lemma.md#o'k)\n\n",
            5,
            "## [Depends](lemma.md#it's) [on](lemma.md#o'k)",
            "Depends on",
        ),
        (
            "## Depends on\n\n[Lemma](lemma.md)\n\n## ![a [b] c](<i(.png>) Proof depends on\n\n",
            9,
            "## ![a [b] c](<i(.png>) Proof depends on",
            "Proof depends on",
        ),
        (
            "## Depends on\n\n[Lemma](lemma.md)\n\n## Proof depends on\x02\n\n",
            9,
            "## Proof depends on\x02",
            "Proof depends on",
        ),
    ],
    ids=[
        "strong",
        "code",
        "emphasis",
        "link",
        "image",
        "link-parentheses",
        "title-parentheses",
        "angle-destination",
        "escaped-parenthesis",
        "title-lone-parenthesis",
        "three-deep",
        "apostrophes",
        "image-brackets",
        "control-character",
    ],
)
def test_a_heading_whose_markup_the_site_leaves_out_warns_once_that_the_site_names_it_otherwise(
    tmp_path: Path, top: str, line: int, written: str, name: str
) -> None:
    # Both read the heading; the site names it by its text, without an image. A link in it is the heading's own, under
    # it too.
    blueprint = _vault(tmp_path, f"{top}See [base] and [C](c.md).\n\n[base]: base.md\n", c="# C\n")

    assert _warnings(blueprint) == [
        f"top: line {line}: the site names the heading '{written}' {name!r} and autoform {written[3:].casefold()!r}; "
        f"from 0.9.0 sections follow the site's headings, so the links below it count under '## {name}'"
    ]


@pytest.mark.parametrize(
    ("top", "cause", "problem"),
    [
        (
            "## Depends on\n\n[Lemma](lemma.md)\n\n   ## Informally uses\n\nSee [m].\n\n[m]: missing.md\n",
            "line 11: autoform reads '   ## Informally uses' as a heading and the site does not, as it is indented",
            "missing.md",
        ),
        (
            "## Informally uses\n\n[Lemma](lemma.md)\n\nDepends on\n---\n\n[M](missing.md)\n",
            "line 12: the site reads 'Depends on' over '---' as a heading and autoform does not",
            "missing.md",
        ),
        (
            "## Informally uses\n\n[Lemma](lemma.md)\n\nDepends on\n---\n\n[Top](top.md)\n",
            "line 12: the site reads 'Depends on' over '---' as a heading and autoform does not",
            "top.md",
        ),
        (
            "## Informally uses\n\n[Lemma](lemma.md)\n\nDepends on\n---\n\nSee [c].\n\n[c]: c.md\n",
            "line 12: the site reads 'Depends on' over '---' as a heading and autoform does not",
            "c.md",
        ),
    ],
    ids=["indented-missing", "setext-missing", "setext-itself", "setext-cycle"],
)
def test_a_link_a_heading_moves_where_the_site_refuses_it_warns_once_for_the_link(
    tmp_path: Path, top: str, cause: str, problem: str
) -> None:
    # Autoform reads it as an informal use and warns, or counts it; the site's heading puts it under '## Depends on'.
    errors = {
        "missing.md": "dependency target does not exist",
        "top.md": "dependency on itself",
        "c.md": "dependency cycle: top -> c -> top",
    }
    blueprint = _vault(tmp_path, top, c="# C\n\n## Depends on\n\n[Top](top.md)\n")

    assert _warnings(blueprint) == [
        f"top: {cause}, so the site shows the link to {problem!r} under '## Depends on' and autoform under "
        f"'## Informally uses'; from 0.9.0 it is an error: {errors[problem]}"
    ]


# No warning where nothing changes.


def test_a_page_both_readers_count_alike_warns_about_nothing(tmp_path: Path) -> None:
    top = (
        "Prose [Lemma](lemma.md), <https://example.org/prose> and\n> ## Notes\n\n"
        '## Depends on\n\n- [Base\n  theorem](base.md)\n- [x <div>y</div> z](lemma.md)\n- <a href="lemma.md">raw</a>\n\n'
        "## Sources\n\n- <https://example.org/a> and [DOI](https://doi.org/10.1/0304-405X(79)90015-1)\n"
    )
    blueprint = _vault(tmp_path, top)

    assert _warnings(blueprint) == []


def test_check_gives_an_article_s_warnings_and_audit_and_other_readers_do_not(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    blueprint = _vault(tmp_path, "## Depends on\n\n- See [base].\n- [base]: base.md\n")
    warning = (
        "line 7: the site shows a link to 'base.md' under '## Depends on' that autoform does not read; from 0.9.0 it "
        "counts as a dependency"
    )

    assert main(["check", str(blueprint), "--no-site-warnings"]) == 0
    assert f"warning: top: {warning}\n" in capsys.readouterr().out
    # Audit warns about coverage links, which check does not read.
    assert [w for w in audit_blueprint(blueprint).warnings if w.code == "site-reading"] == []
    assert load_graph(blueprint).site_reading_warnings == ()


# The cuts: a page that holds no link is not converted, and code is not highlighted.


@pytest.mark.parametrize(
    "text",
    ["[a](a.md)\n", "[a]\n\n[a]: a.md\n", "<https://x.org/a>\n", "<a@b.org>\n", "[a]<!-- note -->(a.md)\n"],
    ids=["inline", "reference", "autolink", "mail", "comment"],
)
def test_a_page_that_can_hold_a_link_is_read(text: str) -> None:
    assert len(site_links(f"# T\n\n{text}")) == 1


def test_a_page_that_cannot_hold_a_link_is_not_converted(monkeypatch: pytest.MonkeyPatch) -> None:
    def fail(page: str) -> None:
        raise AssertionError("converted")

    monkeypatch.setattr(markdown_module, "_site_tree", fail)

    assert site_links("# T\n\nNo link: [a] and [b] (c), x <y> `z`.\n") == []


def test_the_link_converter_is_the_site_s_but_for_highlighting(monkeypatch: pytest.MonkeyPatch) -> None:
    site, links = site_converter(), _link_converter()

    def processors(converter: object) -> list[object]:
        registries = ("preprocessors", "inlinePatterns", "treeprocessors", "postprocessors")
        found = [getattr(converter, name) for name in registries] + [converter.parser.blockprocessors]
        return [
            [
                (item.name, item.priority, type(registry[item.name]))
                for item in sorted(registry._priority, key=lambda item: -item.priority)
            ]
            for registry in found
        ]

    def highlight(converter: object) -> HighlightExtension:
        [extension] = [e for e in converter.registeredExtensions if isinstance(e, HighlightExtension)]
        return extension

    assert processors(links) == processors(site)
    assert [(type(e), e.getConfigs()) for e in links.registeredExtensions] == [
        (type(e), e.getConfigs()) for e in site.registeredExtensions
    ]
    # Superfences takes the fences the site takes; only the highlighter it builds skips Pygments.
    assert highlight(links).get_pymdownx_highlight_settings() == highlight(site).get_pymdownx_highlight_settings()
    assert highlight(site).get_pymdownx_highlight_settings()["use_pygments"]
    assert not highlight(links).get_pymdownx_highlighter()(use_pygments=True).use_pygments
    # The links it reads are the site converter's, on pages with fences, fences with options and indented code too.
    pages = [page for page, _ in LINK_CORPUS + LINK_DESTINATIONS]
    pages.append(
        "```lean\ntheorem x : 1 = 1 := rfl\n```\n\n    [code](c.md)\n\n> ```\n> [q](q.md)\n> ```\n\n[a](a.md)\n"
    )
    for option in ('title="A.lean"', 'linenums="1"', 'hl_lines="1"', 'linenums="2" hl_lines="1" title="A.lean"'):
        pages.append(
            f"```lean {option}\nexample : True := trivial\n```\n\n## Depends on\n\n- [a](a.md)\n\n```lean\n```\n"
        )
    unhighlighted = [site_links(page) for page in pages]
    monkeypatch.setattr(markdown_module, "_link_converter", markdown_module._converter)
    assert unhighlighted == [site_links(page) for page in pages]
    assert 'class="highlight"' in render_html("```lean\ntheorem x : 1 = 1 := rfl\n```\n")
