"""Check and render warn where the site prints a page's layout otherwise than an editor shows it (#908)."""

from __future__ import annotations

import time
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
        # A short formula is named where it is, not where its letter first shows,
        # nor at a display of its own that starts with the same TeX.
        ("---\nsummary: x\n---\n\nx is here.\n\nThe value\n$$x$$\nis.\n", "$$x$$", 8),
        ("Text.\n\n$$x = 1$$\n\nThe value\n$$x$$\nis.\n", "$$x$$", 6),
        # Four spaces past where the marker ends is not in the item: the advice counts from where it starts.
        ("- an item\n\n      $$x = 1$$\n\n- another\n", "$$x = 1$$", 3),
        ("1. an item\n\n       $$x = 1$$\n\n2. another\n", "$$x = 1$$", 3),
        # A display written over two lines is quoted on one, as each warning is a line.
        ("The sum satisfies\n$$\\sum_{i=1}^n a_i\n= S$$\nfor every n.\n", "$$\\sum_{i=1}^n a_i = S$$", 2),
        ("Text $$$$ here.\n", "$$  $$", 1),
        # The converter gives a tab as spaces.
        ("The value\n$$f(x)\t= x$$\nholds.\n", "$$f(x) = x$$", 2),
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
        # Prose about $$ before a display of its own holding the same TeX.
        "Write \\$\\$x = 1\\$\\$ in your editor:\n\n$$\nx = 1\n$$\n",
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
    # A byte-order mark keeps no frontmatter in, as the site reads it.
    assert layout_warnings("\ufeff---\ntags:\n- a\n---\n\nIntro\n- a\n", ["Intro\n- a\n"]) == (f"line 7: {_GLUED}",)


def test_a_list_under_a_code_fence_is_named() -> None:
    """The site leaves a list directly under a fence's closing line in the paragraph the fence stands in."""

    assert _warnings("```lean\ntheorem x\n```\n- item\n- two\n") == (f"lines 4, 5: {_GLUED}",)


@pytest.mark.parametrize(
    "text",
    [
        "- First case:\n  $$\n  x = 1\n  $$\n- Second case:\n  $$\n  x = 2\n  $$\n- Third.\n",
        "1. First case:\n   $$\n   x = 1\n   $$\n2. Second case:\n   $$\n   x = 2\n   $$\n3. Third.\n",
    ],
)
def test_displays_in_consecutive_list_items_are_each_named(text: str) -> None:
    """Obsidian's usual shape: each display ends its item, so the line after
    its closing $$ is written past the next item's marker."""

    assert _warnings(text) == (f"lines 2, 6: display formulas print as text: $$ x = 1 $$, $$ x = 2 $$; {_FOLDED_FIX}",)


def test_a_display_that_ends_its_block_closes_there() -> None:
    """A heading after a display's closing $$ neither runs into its quote nor
    hides the glued list or the display after it."""

    glued = "The set is\n$$\nB = \\{0\\}\n$$\n\n## Next\n\nIntro\n- glued\n- more\n"
    two = "The set is\n$$\nB = \\{0\\}\n$$\n\n## Next\n\nThe map is\n$$\nf = g\n$$\nwith more.\n"

    assert _warnings(glued) == (
        f"line 2: display formulas print as text: $$ B = {{0}} $$; {_FOLDED_FIX}",
        f"lines 9, 10: {_GLUED}",
    )
    assert _warnings(two) == (
        f"lines 2, 9: display formulas print as text: $$ B = {{0}} $$, $$ f = g $$; {_FOLDED_FIX}",
    )


def test_a_display_never_typeset_is_named_past_one_of_its_own_with_the_same_tex() -> None:
    text = (
        "Text.\n\n$$\n\\begin{aligned}\na &= b\n\\end{aligned}\n$$\n\n"
        "The sum is\n$$\n\\begin{aligned}\nc &= d\n\\end{aligned}\n$$\nwith more.\n"
    )
    # The converter gives a tab in the typeset one as spaces.
    tab = "$$\nf(x)\t= x\n$$\n\nText\n$$\nf(x) = x\n$$\nmore.\n"

    assert _warnings(text) == (
        f"line 10: display formulas print as text: $$ \\begin{{aligned}} c &= d \\end{{aligne...; {_FOLDED_FIX}",
    )
    assert _warnings(tab) == (f"line 6: display formulas print as text: $$ f(x) = x $$; {_FOLDED_FIX}",)


def test_a_display_in_a_box_is_named_past_one_typeset_in_a_box_before() -> None:
    """A leaf's statement and notes are read as boxes of their own: a proof
    restating its statement's display is named where the proof writes it."""

    text = "# Lemma\n\nWe have\n\n$$x^2 \\geq 0.$$\n\n## Proof\n\nIndeed, $$x^2 \\geq 0.$$ so done.\n"
    boxes = ["We have\n\n$$x^2 \\geq 0.$$\n", "## Proof\n\nIndeed, $$x^2 \\geq 0.$$ so done.\n"]

    assert layout_warnings(text, boxes) == (f"line 9: display formulas print as text: $$x^2 \\geq 0.$$; {_FOLDED_FIX}",)


def test_prose_about_dollars_leaves_each_display_after_it_named() -> None:
    """An escaped $$ prints as a display's would, and is stepped over where
    it is written, in the same box or one before; one not found there is
    taken for no later display's."""

    text = (
        "To start an aligned display, type \\$\\$\\begin{aligned}\\$\\$.\n\nThe value $$x$$ is known.\n\n"
        "We get\n$$\n\\begin{aligned}\na &= b\n\\end{aligned}\n$$\nas claimed.\n"
    )
    boxed = "Type \\$\\$x\\$\\$ for one.\n\nIndeed,\n$$\nx\n$$\nso.\n"
    # The site prints "*  5*" as emphasis, which the search does not read.
    unread = "Pay \\$$*  5* now.\n\nThe sum is\n$$*\n5\n$$\nhere.\n"

    assert _warnings(text) == (
        f"lines 3, 6: display formulas print as text: $$x$$, $$ \\begin{{aligned}} a &= b \\end{{aligne...; "
        f"{_FOLDED_FIX}",
    )
    assert layout_warnings(boxed, ["Type \\$\\$x\\$\\$ for one.\n", "Indeed,\n$$\nx\n$$\nso.\n"]) == (
        f"line 4: display formulas print as text: $$ x $$; {_FOLDED_FIX}",
    )
    assert _warnings(unread) == (f"line 4: display formulas print as text: $$ * 5 $$; {_FOLDED_FIX}",)


def test_a_row_break_before_a_closing_dollar_pair_leaves_it_written() -> None:
    """``\\\\`` is an escaped backslash, so the $$ after it closes the display."""

    text = "We have\n$$\na = b \\\\\nc = d \\\\$$\nso.\n\nThen\n$$\ne = f\n$$\nok.\n"

    assert _warnings(text) == (
        f"lines 2, 8: display formulas print as text: $$ a = b \\ c = d \\ $$, $$ e = f $$; {_FOLDED_FIX}",
    )


@pytest.mark.parametrize(
    ("text", "lines"),
    [
        ("- [A](a.md)\n\nThe conditions:\n- $x \\in A$\n- $y \\in B$\n", "lines 4, 5"),
        ("Let:\n\n- $G$ be a group\n\nAssume:\n- $x > 0$\n- $y > 0$\n", "lines 6, 7"),
        # An autolink prints without its brackets.
        ("Text\n- <https://x.org> site\n", "line 2"),
        # An earlier list's later item, or a nested one, with the same text is under no line of text.
        (
            "Hypotheses:\n\n- $f$ is continuous\n- $f$ is bounded\n\n"
            "By assumption:\n- $f$ is bounded\n- $g$ is bounded\n",
            "lines 7, 8",
        ),
        ("Hypotheses:\n\n1. $f$ is continuous\n   - $f$ is bounded\n\nBy assumption:\n- $f$ is bounded\n", "line 7"),
        # A formula carried onto the next line of a quote.
        (
            "> [!note] Continuity\n> The map is continuous when:\n"
            "> - $\\forall \\varepsilon > 0 \\implies\n>   d(x, y) < \\varepsilon$\n",
            "line 3",
        ),
    ],
)
def test_a_glued_list_is_named_where_it_is_not_at_an_earlier_list(text: str, lines: str) -> None:
    """Each formula is matched by its TeX, and a glued item only where a line
    of text heads it, so a glued list is not found at a list line above it."""

    assert _warnings(text) == (f"{lines}: {_GLUED}",)


@pytest.mark.parametrize(
    ("text", "warning"),
    [
        ("x\n- " + ">" * 30 + "\n", f"line 2: {_GLUED}"),
        ("x\n- " + "~" * 30 + "\n", f"line 2: {_GLUED}"),
        (
            "3. " + "\\>" * 30 + " b\n",
            "line 1: numbered lists that start at 3 are numbered from 1 on the site; number each from 1",
        ),
        ("a $$ " + ">" * 30 + " b\n", f"line 1: display formulas print as text: $$ {'>' * 30} b $$; {_FOLDED_FIX}"),
        ("- `" + "a" * 60 + "` returns the value.\n\nText\n- `foo` `bar` `baz` are aliases.\n", f"line 4: {_GLUED}"),
        (
            "".join(f"- `Nat.Prime.eq_one_or_self_of_dvd_{index:02d}` gives it.\n" for index in range(16))
            + "\nThe cases:\n- `h₁` `h₂` `h₃` cover them.\n",
            f"line 19: {_GLUED}",
        ),
        (
            ("- `" + "x" * 100 + "`\n") * 200 + "\nText above\n- [`a`](u)[`b`](v)[`c`](w)`d` x\n",
            f"line 203: {_GLUED}",
        ),
    ],
)
def test_a_line_of_markup_or_code_spans_is_named_in_time(text: str, warning: str) -> None:
    """Markup and code each match only what the next character of the line
    cannot: when two could take the same characters, a line of 30 > took a
    minute, and each list line opening with a long code span took seconds."""

    started = time.perf_counter()
    warnings = _warnings(text)
    elapsed = time.perf_counter() - started

    assert warnings == (warning,)
    # Measured at a few thousandths of a second; the bound leaves room for a loaded CI machine.
    assert elapsed < 10, f"layout_warnings took {elapsed:.1f} s"


def test_a_glued_item_of_many_formulas_is_named_in_time() -> None:
    """The item's own line is not written as it prints, and the next list
    line holds many formulas: a pattern that let each formula match anything
    took seconds at 7 and 40 formulas, more with each, and stalled check."""

    glued = "- " + ", ".join(f"${letter}$" for letter in "abcdefghijkl") + " <https://x.org>"
    text = "Intro\n" + glued + "\n\n- " + ", ".join(f"$x_{{{index}}}$" for index in range(120)) + "\n"

    started = time.perf_counter()
    warnings = _warnings(text)
    elapsed = time.perf_counter() - started

    assert warnings == (f"line 2: {_GLUED}",)
    # Measured at a few hundredths of a second; the bound leaves room for a loaded CI machine.
    assert elapsed < 10, f"layout_warnings took {elapsed:.1f} s"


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
        # CommonMark starts no list at an escaped marker, nor is one found at a later list's line.
        "A line\n\\- a\n\\* b\n\\+ c\n1\\. d\n",
        "\\- a\nb\n\n- a\n",
        "A line\n\\- a\n\n- a\n",
        "A line\n\\- a\n\n- b\n- a\n",
    ],
)
def test_a_list_the_site_prints_as_an_editor_shows_it_is_not_named(text: str) -> None:
    assert _warnings(text) == ()


@pytest.mark.parametrize(
    "text",
    [
        "Text.\n\n0. > $a$ quoted\n",
        "Text.\n\n0. - an item\n",
        "Text.\n\n0. `x`\n   more\n",
        "> [!proof]\n>\n> 0. $\\forall x \\implies\n>    y$\n> 1. Then.\n",
    ],
)
def test_a_list_not_starting_at_1_is_named_through_a_quote_list_or_code_its_item_opens_with(text: str) -> None:
    assert _warnings(text) == (
        "line 3: numbered lists that start at 0 are numbered from 1 on the site; number each from 1",
    )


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
