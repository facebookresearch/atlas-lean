"""Check and render warn where the site prints a page's layout otherwise than an editor shows it (#908)."""

from __future__ import annotations

from pathlib import Path

import pytest

from autoform_cli.__main__ import main
from autoform_cli.markdown import render_html
from autoform_cli.ui.markdown_html import _convert_body
from autoform_cli.ui.publishable import _rendered_article, _site_converter, layout_warnings
from autoform_cli.ui.render import render_site
from tests.ui.test_site_math import _vault, _with_base_notes, _with_narrative

_FOLDED_FIX = (
    "the site typesets $$...$$ only as a block of its own, so give each a blank line above and below, "
    "with $$ at the start of its line and nothing after the closing $$; in a list item, indent it four spaces "
    "more than the item's marker"
)
_GLUED = (
    "a list directly under a line of text prints as that paragraph's text, markers included; "
    "put a blank line above the list"
)


def _warnings(text: str) -> tuple[str, ...]:
    return layout_warnings(text, [text])


def test_a_display_under_a_line_of_text_is_named() -> None:
    """The issue's two displays: one prints inline between two $, the other
    is never typeset."""

    text = (
        "The sum satisfies\n$$a^2 + b^2 = c^2$$\nfor every triple.\n\n"
        "The set is\n$$\nB = \\{0\\}\n$$\nwith one point.\n"
    )

    assert _warnings(text) == (
        f"lines 2, 6: display formulas print as text: $$a^2 + b^2 = c^2$$, $$ B = {{0}} $$; {_FOLDED_FIX}",
    )
    # The display never typeset is named where it opens, whichever comes first.
    later = (
        "The set is\n$$\nB = \\{0\\}\n$$\nwith one point.\n\n"
        "The sum satisfies\n$$a^2 + b^2 = c^2$$\nfor every triple.\n"
    )
    assert _warnings(later) == (
        f"lines 2, 8: display formulas print as text: $$ B = {{0}} $$, $$a^2 + b^2 = c^2$$; {_FOLDED_FIX}",
    )


@pytest.mark.parametrize(
    ("text", "quoted", "line"),
    [
        ("- an item\n  $$x = 1$$\n- another\n", "$$x = 1$$", 2),
        ("Inline $a$ and then $$y$$ mid-sentence.\n", "$$y$$", 1),
        ("> A quote\n> $$x + 1$$\n> goes on.\n", "$$x + 1$$", 2),
        # Indented as the item's text, two spaces, a display still folds; so does one indented at the top.
        ("- an item\n\n  $$x = 1$$\n\n- another\n", "$$x = 1$$", 3),
        ("Text.\n\n  $$a = b$$\n\nMore.\n", "$$a = b$$", 3),
        # A short formula is named where it is, not where its letter first shows.
        ("---\nsummary: x\n---\n\nx is here.\n\nThe value\n$$x$$\nis.\n", "$$x$$", 8),
    ],
)
def test_a_display_folded_anywhere_is_named(text: str, quoted: str, line: int) -> None:
    assert _warnings(text) == (f"line {line}: display formulas print as text: {quoted}; {_FOLDED_FIX}",)


@pytest.mark.parametrize(
    "text",
    [
        "The set is\n\n$$\nB = \\{0\\}\n$$\n\nwith one point.\n",
        "Text.\n\n$$a = b$$\n\nMore.\n",
        "- an item\n\n    $$x = 1$$\n\n- another\n",
        "1. an item\n\n    $$x = 1$$\n\n2. another\n",
        "Two $a$$b$ formulas side by side.\n",
        "A price of \\$\\$ and code `$$x$$`.\n",
        "```\ntext\n$$x$$\n```\n",
        "```mermaid\ngraph TD\nA[$$x$$] --> B\n```\n",
        "> ```mermaid\n> graph TD\n> A[$$x$$] --> B\n> ```\n",
        "A price of \\$$5 here.\n",
    ],
)
def test_a_display_of_its_own_or_a_dollar_shown_as_typed_is_not_named(text: str) -> None:
    assert _warnings(text) == ()


@pytest.mark.parametrize(
    "shown",
    [
        "A price of \\$\\$ here.",
        "```mermaid\ngraph TD\nA[$$x$$] --> B\n```",
        "See [a](x$$y.md) here.",
        "Write `$$ B $$` for it.",
    ],
)
def test_a_dollar_the_text_does_not_write_as_a_display_is_not_named_beside_one_it_does(shown: str) -> None:
    """Each $$ the page prints counts only where its own line writes it."""

    text = f"{shown}\n\nThe set is\n$$\nB\n$$\nwith one point.\n"
    line = text.count("\n", 0, text.index("$$\nB")) + 1

    assert _warnings(text) == (f"line {line}: display formulas print as text: $$ B $$; {_FOLDED_FIX}",)


def test_a_display_or_list_written_twice_names_each_line() -> None:
    text = "One\n$$x$$\nx is it.\n\nTwo\n$$x$$\nend.\n\nIntro\n- a\n\nIntro\n- a\n\nSee case 0. zero here.\n\n0. zero\n"

    assert _warnings(text) == (
        f"lines 2, 6: display formulas print as text: $$x$$; {_FOLDED_FIX}",
        f"lines 10, 13: {_GLUED}",
        "line 17: numbered lists that start at 0 are numbered from 1 on the site; number each from 1",
    )


def test_a_lead_in_line_glued_to_a_list_in_a_quote_or_under_frontmatter_is_named() -> None:
    assert _warnings("> Text\n> - one\n> - two\n") == (f"lines 2, 3: {_GLUED}",)
    assert layout_warnings("---\ntags:\n- a\n---\n\nIntro\n- a\n", ["Intro\n- a\n"]) == (f"line 7: {_GLUED}",)


def test_a_display_left_open_is_named_and_a_start_is_given_as_a_number() -> None:
    assert _warnings("Text\n$$ a = b\nmore.\n") == (
        f"line 2: display formulas print as text: $$ a = b more. $$; {_FOLDED_FIX}",
    )
    assert _warnings("Text.\n\n007. x\n") == (
        "line 3: numbered lists that start at 7 are numbered from 1 on the site; number each from 1",
    )


def test_a_list_glued_to_its_lead_in_line_and_one_not_starting_at_1_are_named() -> None:
    """The issue's lists: CommonMark lets a bullet with content, or 1., start
    a list under a paragraph line, and the site's converter does not; and the
    site numbers every list from 1."""

    text = (
        "This chapter uses two conventions:\n- sums over the empty set are zero\n- indices are **natural**\n\n"
        "0. the empty case\n1. the single case\n\n"
        "Text\n* a [linked](page.md) star\n1. one\n2. two, which CommonMark does not let start a list\n"
    )

    assert _warnings(text) == (
        f"lines 2, 3, 9, 10: {_GLUED}",
        "line 5: numbered lists that start at 0 are numbered from 1 on the site; number each from 1",
    )


@pytest.mark.parametrize(
    "text",
    [
        "Intro:\n\n- a\n- b\n\n1. x\n2. y\n",
        "A line\n2. that CommonMark does not let interrupt it\n",
        "A line\n*\nwith a bare star.\n",
        "A wrapped line\nholding a - dash\n\n- dash\n",
        "Read\nthe section 1. Then go on.\n",
        "1. one\n\n3. a later item of the same list\n",
        "Text.\n\n01. one\n02. two\n",
        # CommonMark starts no list at an escaped marker.
        "A line\n\\- a\n\\* b\n\\+ c\n1\\. d\n",
        "\\- a\nb\n\n- a\n",
    ],
)
def test_a_list_the_site_prints_as_an_editor_shows_it_is_not_named(text: str) -> None:
    assert _warnings(text) == ()


def test_the_lines_of_an_untypeset_display_are_tex_not_a_list() -> None:
    assert _warnings("The set is\n$$\na\n+ b\n- c\n$$\nwith one point.\n") == (
        f"line 2: display formulas print as text: $$ a + b - c $$; {_FOLDED_FIX}",
    )


def test_a_nul_or_a_list_number_python_cannot_convert_stops_nothing() -> None:
    """A NUL, as a PDF paste can leave, is the author's text, not a formula;
    a list number is compared as written."""

    text = "Text \x00 here $x$.\n\nThe sum\n$$a = b$$\nfor all $y$.\n"
    number = "9" * 4400

    assert _warnings(text) == (f"line 4: display formulas print as text: $$a = b$$; {_FOLDED_FIX}",)
    assert _warnings(f"Text.\n\n{number}. x\n") == (
        f"line 3: numbered lists that start at {number} are numbered from 1 on the site; number each from 1",
    )


def test_render_numbers_every_list_from_1_after_check_reads_a_start() -> None:
    """Only the checker's converter marks a list's start; the converters
    render publishes with are others, and stay as the site's."""

    text = "Text.\n\n0. a\n"
    _site_converter()

    assert 'start="0"' in _rendered_article(text)[0]
    assert "start=" not in render_html(text)
    assert "start=" not in _convert_body(text)[0]


def test_check_and_render_name_each_published_part_and_publish_it_as_written(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """A chapter is read a stretch at a time and a leaf by its boxes, each
    warning naming the line in its file; the page is published as written.
    A slot line under a line of prose, a leaf's Depends on list, and the
    README past its lead are no text the site prints in a paragraph."""

    blueprint = _vault(tmp_path)
    _with_narrative(
        blueprint, "## Definitions\n\nThe sum satisfies\n$$a = b$$\nfor all.\n\nWe define:\n- [Base](base.md)"
    )
    _with_base_notes(blueprint, "Text\n- one\n- two")
    top = blueprint / "roadmap/top.md"
    top.write_text(
        top.read_text(encoding="utf-8").replace("## Depends on\n\n", "## Depends on\n\nIt uses:\n"), encoding="utf-8"
    )
    readme = blueprint / "README.md"
    readme.write_text(readme.read_text(encoding="utf-8") + "\nMore\n- glued\n", encoding="utf-8")
    warnings = [
        f"roadmap: line 11: display formulas print as text: $$a = b$$; {_FOLDED_FIX}",
        f"base: lines 8, 9: {_GLUED}",
    ]

    assert main(["check", str(blueprint)]) == 0
    out = capsys.readouterr().out
    layout = ("display formulas", "a list directly", "numbered lists")
    assert [line for line in out.splitlines() if any(kind in line for kind in layout)] == [
        f"warning: {warning}" for warning in warnings
    ]
    report = render_site(blueprint, tmp_path / "out", lean_root=blueprint.parent)
    assert [warning for warning in report.warnings if any(kind in warning for kind in layout)] == warnings
    assert "bp-as-typed" not in (tmp_path / "out/roadmap/README.md").read_text(encoding="utf-8")


def test_a_page_shown_as_typed_gets_no_layout_warning(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    """Render shows such a page as typed, so its layout is never printed."""

    blueprint = _vault(tmp_path)
    _with_base_notes(blueprint, "Some <b>bold</b>, and\n$$a = b$$\nfolded.")

    assert main(["check", str(blueprint)]) == 0
    out = capsys.readouterr().out
    assert "base: the site shows it as typed until these are fixed" in out
    assert "display formulas print as text" not in out
