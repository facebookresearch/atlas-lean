"""What the site publishes of an article: the Markdown its converter may render."""

from __future__ import annotations

import html
import re
import sys
import unicodedata
from bisect import bisect_left, bisect_right
from collections import Counter
from functools import cached_property, lru_cache
from html.parser import HTMLParser
from typing import Iterable, Iterator

import markdown as markdown_renderer
from markdown.extensions.attr_list import get_attrs_and_remainder

from ..markdown import (
    FORMULA_CLASS,
    SITE_EXTENSION_CONFIGS,
    SITE_EXTENSIONS,
    INLINE_CODE,
    PAGE_HEADER,
    content_lines,
    first_unclosed_fence,
    frontmatter_end,
    published_markdown,
    published_page,
    strip_line_comments,
)
from ..tex_macros import NEUTRALISED, TEX_MACROS


#: Raw HTML in CommonMark's grammar: open and closing tags, and the openers of
#: comments, declarations, and processing instructions, closed or not.
_HTML_TAG = re.compile(
    r"<\?[^>\n]*>?|<![A-Za-z\[][^>\n]*>?"
    r"|</?[A-Za-z][A-Za-z0-9-]*"
    r"(?:\s+[A-Za-z_:][A-Za-z0-9_.:-]*(?:\s*=\s*(?:[^\s\"'=<>`]+|'[^']*'|\"[^\"]*\"))?)*\s*/?>"
)
_HTML_NAME = re.compile(r"<[!?](?:\[CDATA\[|[A-Za-z]*)|</?[A-Za-z][A-Za-z0-9-]*")
#: Character references as the site's Markdown converter reads them, which
#: takes a number without its semicolon and any name with one.
_LOOSE_HTML_ENTITY = re.compile(r"&(?:#[0-9]+;?|#[xX][0-9A-Fa-f]+;?|[A-Za-z][A-Za-z0-9]*;)")
#: A character reference by number, its leading zeros apart from its digits.
_NUMERIC_REFERENCE = re.compile(r"&#(?:([xX])0*([0-9A-Fa-f]+)|0*([0-9]+))")
#: How to write what raw HTML in a page was reached for.
_RAW_HTML_FIX = (
    "write it in Markdown (a blank line or a trailing backslash for a break, a heading or list for a section), "
    "or in code to show it as typed; in a formula, put a space after <"
)


def _raw_html_errors(text: str, code: Iterable[str] = ()) -> tuple[str, ...]:
    """Name the raw HTML in ``text`` outside the pieces of ``code`` the site's
    converter shows as code: tags, comments, declarations, processing
    instructions, and character references a browser reads, formulas
    included; a space after "<" keeps a formula clear.

    Each is found in the source and excused only by as many occurrences of it
    in code. A reference a browser shows as typed, such as ``&D;``, which
    names no character, is no HTML."""

    pieces = list(code)
    errors: list[str] = []
    if text.count("<!--") > sum(piece.count("<!--") for piece in pieces):
        errors.append("HTML comments are not allowed: they hide the text they enclose")
    tags = Counter(html_names(text))
    for piece in pieces:
        tags.subtract(html_names(piece))
    names = [name for name, count in tags.items() if count > 0]
    if names:
        errors.append("raw HTML is not allowed: " + ", ".join(names) + "; " + _RAW_HTML_FIX)
    # References are counted as the converter read them, cut to a length
    # Python converts, and named as they were written.
    written: dict[str, str] = {}
    references: Counter[str] = Counter()
    for entity in _LOOSE_HTML_ENTITY.findall(text):
        read = _bounded_references(entity)
        written.setdefault(read, entity)
        references[read] += 1
    for piece in pieces:
        references.subtract(_bounded_references(entity) for entity in _LOOSE_HTML_ENTITY.findall(piece))
    entities = [
        entity_name(written[read]) for read, count in references.items() if count > 0 and _live_reference(read)
    ]
    if entities:
        errors.append(
            "HTML character references are not allowed: " + ", ".join(entities) + "; type the character itself"
        )
    return tuple(errors)


def html_names(text: str) -> list[str]:
    """The name of each piece of HTML :data:`_HTML_TAG` finds in ``text``.

    A declaration or processing instruction runs, by the pattern, to the
    first ``>``, which a reader of the vault and the site's converter each
    place elsewhere; the tags written inside one are named too, so none goes
    unmentioned."""

    names: list[str] = []
    position = 0
    while (markup := _HTML_TAG.search(text, position)) is not None:
        name = _HTML_NAME.match(text, markup.start()).group()
        if name.startswith(("<!", "<?")):
            names.append(name)
            position = markup.start() + len(name)
        else:
            names.append(name + ">")
            position = markup.end()
    return names


#: An attribute list as written, around what the site's converter reads.
_ATTRIBUTE_LIST = r"\{{:?[ ]*{}[ ]*\}}"


def publishable_article(text: str) -> tuple[str, tuple[str, ...], tuple[str, ...]]:
    """The page a site may publish for an article, what keeps it from being
    published as written, and the notation its formulas define.

    Articles are Markdown and TeX. Raw HTML in one would reach the published
    page as markup that can restyle it, show an approval nobody gave, or run
    script, and the reviewers who approve articles do not own the site's
    templates. The page is :func:`~autoform_cli.markdown.published_page`'s:
    the frontmatter, which the theme would print unescaped, is replaced, and
    complete HTML comments outside code, a common way to leave a note, are
    dropped rather than reported, so a comment a browser would end sooner than
    the pattern does exposes nothing; one in code is shown as typed, as in the
    vault. What remains is reported when :func:`_raw_html_errors` finds HTML in
    it outside code, or when the site's Markdown renderer would pass any of it
    through as raw HTML: the two parse markup differently, and the renderer's
    reading is what gets published. Every piece the site can publish is read,
    as :func:`~autoform_cli.markdown.published_markdown` gives it, so the text
    checked is the text published.

    And it is reported for an attribute list, or a code fence's braces that do
    more than name its language, which could give its text an id, a class or
    a style that makes it look like the site's own marks, cover the page, or
    be drawn as a diagram.

    And it is reported for a link, an image, or a link definition, used or
    not, that leads anywhere but the site's own pages and http, https, and
    mailto addresses: a ``javascript:`` or ``data:`` one runs or shows what
    it holds on the site's origin.

    Render publishes a page with any of these as :func:`shown_as_typed`, and
    check warns about each; neither stops. The notation is a separate list:
    a formula that defines a command, or uses one the site turns off, shows
    an error in red where it stands, and nothing else on the page changes.
    """

    visible = published_page(text)
    errors: list[str] = []
    attributes: list[tuple[str, str]] = []
    defining: dict[str, None] = {}
    page_fence = False
    _READ_HTML.clear()
    left = _frames_left()
    for piece, (source, markdown) in enumerate(published_markdown(visible)):
        rendered, passed, assigned, unclosed, defined = _rendered_article(markdown)
        _READ_HTML[markdown, left] = rendered
        reading = _RenderedText()
        reading.feed(rendered)
        reading.close()
        defining.update(dict.fromkeys(_TEX_DEFINITION.findall("\n".join(reading.formulas))))
        # A formula the converter read is escaped as code is, so its text
        # excuses the markup it spells, as a code span's does.
        shown = [*reading.code, *reading.formulas]
        found = [_lines_naming(text, _named_markup(error)) + error for error in _raw_html_errors(source, shown)]
        if passed and not found:
            blocks = dict.fromkeys(passed)
            shown = ", ".join(repr(block[:40]) for block in blocks)
            starts = [re.compile(re.escape(line.strip())) for block in blocks for line in block.splitlines()[:1] if line.strip()]
            named = _lines_naming(text, starts)
            opened = _lines_naming(text, [_TAG_OPENING])
            if not named and opened:
                # What passed is the site's own markup, which a < before a
                # letter, as in a formula, opened a tag that runs on over.
                found.append(
                    opened
                    + "raw HTML is not allowed: the site would read a < before a letter as the start of a tag, "
                    + f"and publish {shown} after it as HTML; in a formula, put a space after <, as in $a < b$"
                )
            else:
                found.append(
                    named
                    + f"raw HTML is not allowed: the site would publish {shown} as HTML; write it in Markdown, or in code to show it as typed"
                )
        if unclosed is not None:
            page_fence = page_fence or piece == 0
            opener = unclosed.strip()
            numbers = [number for number, line in enumerate(text.splitlines(), start=1) if line.expandtabs(4).strip() == opener]
            fence = re.match(r"[> ]*(`{3,}|~{3,})", unclosed)
            found.append(
                (f"line {numbers[-1]}: " if numbers else "")
                + "code fence is not closed: the site would read it on into what autoform render puts after this "
                + f"text, to the next fence on the page; close it with a line of {fence.group(1) if fence else '```'}"
            )
        else:
            # The site ends an indented fence at the next line at the margin and
            # reads a fence with options it rejects as text, but coverage, the
            # link checks and render's link rewriting read every fence left open
            # on to the end of the text, so the page is shown as typed (#201).
            source_lines = source.splitlines()
            at = first_unclosed_fence(source_lines)
            # The page's own warning already names a fence its statement or notes leave open.
            if at is not None and not (piece and page_fence):
                page_fence = page_fence or piece == 0
                line = _open_fence_line(text, source_lines[at], page=piece == 0)
                fence = re.match(r"( *)(`{3,}|~{3,})(.*)", source_lines[at])
                indent, marker, options = fence.groups() if fence else ("", "```", "")
                # The site reads an opener with options it rejects as text, so alone at
                # the margin it leaves no fence open; it closes an indented fence only
                # at the same indent. Each needs its own fix, and both can apply.
                rejected = _rendered_article(f"{marker}{options}\n")[3] is None
                spaces = f"{len(indent)} space{'s' if len(indent) > 1 else ''}"
                found.append(
                    (f"line {line}: " if line else "")
                    + "code fence is not closed: autoform reads the rest of this text as code, which the site does not; "
                    + ("keep only options the site accepts, such as its language, and " if rejected else "")
                    + f"close it with a line of {marker}"
                    + (f" indented {spaces}, as its opening line is" if indent else "")
                )
        schemes = list(dict.fromkeys(filter(None, map(_unsafe_scheme, [*reading.destinations, *defined]))))
        if schemes:
            found.append(
                _lines_naming(text, [re.compile(re.escape(scheme) + r"[\t\n\r]*:", re.IGNORECASE) for scheme in schemes])
                + "links are not allowed to " + ", ".join(f"{scheme}:" for scheme in schemes)
                + " addresses: the site links only to its own pages and to http:, https:, and mailto: addresses; "
                + "link to a page or such an address, or put the address in code to show it as typed"
            )
        errors.extend(found)
        attributes.extend(assigned)
    errors.extend(_attribute_errors(text, attributes))
    notation: tuple[str, ...] = ()
    if defining:
        named = [re.compile(re.escape(f"\\{name}") + "(?![A-Za-z])") for name in defining]
        notation = (
            _lines_naming(text, named)
            + "formulas define or use "
            + ", ".join(f"\\{name}" for name in defining)
            + ": the site ignores notation an article defines and turns these commands off, so each shows "
            + f"an error in red; put the project's notation in blueprint/{TEX_MACROS}",
        )
    return visible, tuple(dict.fromkeys(errors)), notation


#: What stands for a formula, and for code, in the text :class:`_Layout` reads;
#: the author's own are read as spaces.
_FORMULA, _CODE = "\x00", "\x01"
#: A line CommonMark lets interrupt a paragraph to start a list, which the
#: site's converter leaves in the paragraph: a bullet with content, or ``1.``.
_GLUED_ITEM = re.compile(r" {0,3}([-*+]|1\.)[ \t]+(\S.*)")
#: A ``$$`` as written, not escaped: a backslash escapes it unless it is
#: escaped itself, as the ``\\`` that ends a row of TeX.
_DOLLARS = r"(?<!(?<!\\)\\)\$\$"
_WRITTEN_DOLLARS = re.compile(_DOLLARS)
#: A ``$$`` the site prints: as written, or with either dollar escaped or both.
_PRINTED_DOLLARS = r"(?<!(?<!\\)\\)(?:\\?\$){2}"
#: An opening ``$$`` with nothing but spaces and code before the next.
_EMPTY_DISPLAY = re.compile(rf"{_DOLLARS}(?=[\s>{_CODE}]*\$\$)")
#: A ``$`` on either side of a formula, as the site prints a display folded
#: into the text: an inline formula inside the display's ``$$``.
_FOLD = re.compile(re.escape(f"${_FORMULA}$"))
#: A line that starts a list item, which a glued list or a numbered list's
#: start needs; a ``$$`` is what a display needs.
_LIST_LINE = re.compile(r"^[ \t>]*(?:[-*+]|\d+\.)[ \t]", re.M)


def layout_warnings(text: str, pieces: Iterable[str]) -> tuple[str, ...]:
    """What the site prints otherwise than an editor such as Obsidian shows
    it, read from its converter's HTML of ``pieces``, the Markdown it
    publishes of the file ``text``, in order: a display formula folded into
    the text around it, a list glued to the line above it, and a numbered
    list that does not start at 1, which the site numbers from 1. One warning
    for each, naming the lines of ``text`` where it is found; none stops
    render. A ``$$`` or a list marker the page prints is counted only where
    ``text`` writes it, unescaped and outside code."""

    lines = _Lines(text)
    folded: list[tuple[str, int | None]] = []
    glued: list[int] = []
    starts: list[tuple[str, int | None]] = []
    # The TeX of the displays typeset in pieces with no display to find, which
    # the search steps over once a later piece has one.
    passed: list[str] = []
    # Whether a $$ the page prints has not been found: an escaped one left
    # behind could then be taken for a later display's, so none is.
    lost = False
    left = _frames_left()
    for markdown in pieces:
        # Each finding needs one of these written in the piece: the rest is
        # converted for nothing, as most of a large site is. An escaped $$,
        # \$\$ or $\$, is read too, so the search steps over it.
        if "$$" not in markdown and "$\\$" not in markdown and not _LIST_LINE.search(markdown):
            continue
        reading = _Layout()
        # A page's read has just converted the pieces it prints, and with as
        # many frames left, converting one again gives the same HTML.
        rendered = _READ_HTML.get((markdown, left))
        reading.feed(_rendered_article(markdown)[0] if rendered is None else rendered)
        reading.close()
        printed = _FOLD.sub("   ", reading.text)
        # The displays the page prints, in order, each with how it is written:
        # one folded into the text, each $$ left in the text by one never
        # typeset, with no pattern yet, and, where there are any of those,
        # one typeset, which the search steps over.
        displays: list[tuple[int, str | None, re.Pattern[str] | None]] = []
        for match in _FOLD.finditer(reading.text):
            tex = reading.formulas[bisect_left(reading.places, match.start() + 1)]
            tex = tex.strip().removeprefix("\\(").removesuffix("\\)").strip()
            written = r"\s+".join(map(re.escape, tex.splitlines()[0][:30].split())) if tex else ""
            pattern = re.compile(rf"{_DOLLARS}{written}[\s\S]*?\$\$")
            displays.append((match.start(), "$$" + " ".join(tex.split()) + "$$", pattern))
        displays.extend((match.start(), None, None) for match in re.finditer(re.escape("$$"), printed))
        if not displays:
            passed.extend(tex for tex in reading.formulas if tex.startswith("\\["))
        else:
            for tex in passed:
                if (pattern := _typeset(tex)) is not None and (match := lines.search("displays", pattern)):
                    lines.take("displays", match)
            passed.clear()
            displays.extend(
                (at, None, pattern)
                for at, tex in zip(reading.places, reading.formulas)
                if (pattern := _typeset(tex)) is not None
            )
        displays.sort(key=lambda display: display[0])
        # After each display, the next one that is not a $$ left in the text.
        anchors: list[re.Pattern[str] | None] = []
        anchor = None
        for _at, _quote, pattern in reversed(displays):
            anchors.append(anchor)
            anchor = pattern or anchor
        anchors.reverse()
        dollars = [at for at, _quote, pattern in displays if pattern is None]
        following = dict(zip(dollars, [*dollars[1:], len(printed)]))
        found: list[tuple[int, str | None, int | None]] = []
        written_marks: list[tuple[int, int]] = []
        for (at, quote, pattern), anchor in zip(displays, anchors):
            if pattern is not None:
                match = lines.search("displays", pattern)
                line = lines.take("displays", match) if match else None
                if quote is not None:
                    found.append((at, quote, line))
                continue
            # A display's closing $$ can end its block, as in a list item, so
            # the line after it may be written past a marker: it is the next
            # $$ written. An opening one is found by the line printed after it.
            if len(written_marks) % 2:
                match = lines.search("displays", _WRITTEN_DOLLARS)
            elif (after := reading.written(printed, at + 2, following[at], code=False)) is not None:
                dollars = _DOLLARS if lost else _PRINTED_DOLLARS
                match = lines.search("displays", re.compile(rf"({dollars})[\s>{_CODE}]*{after}"))
                if match and match[1] != "$$":
                    # Escaped, as in prose about $$: printed, but not a display.
                    lines.take("displays", match, end=match.end(1))
                    continue
            elif following[at] < len(printed):
                # Nothing printed before the next $$: an empty display.
                match = lines.search("displays", _EMPTY_DISPLAY)
            else:
                match = None
            if match and anchor and anchor.match(lines.text, match.start()):
                # An escaped one, as in prose about $$, would be found where only
                # the next display is written, which it leaves nowhere to be found.
                if not anchor.search(lines.text, match.end()):
                    match = None
            if match:
                written_marks.append((at, lines.take("displays", match)))
            else:
                lost = True
        # The $$ written in the text, paired in order.
        pairs = list(zip(written_marks[::2], [*(at for at, _line in written_marks[1::2]), len(printed)]))
        for (opening, line), closing in pairs:
            shown = " ".join(printed[opening + 2 : closing].replace(_FORMULA, " ").replace(_CODE, " ").split())
            found.append((opening, f"$$ {shown} $$", line))
        folded.extend((quote, line) for _at, quote, line in sorted(found, key=lambda each: each[0]) if quote)
        for at, paragraph in reading.paragraphs:
            for index, line_text in enumerate(paragraph.splitlines(keepends=True)):
                item = _GLUED_ITEM.match(line_text) if index else None
                # A line of an untypeset display is TeX, not a list.
                if item and not any(opening < at < closing for (opening, _line), closing in pairs):
                    rest = reading.written(reading.text, at + item.start(2), at + item.end(2)) or ""
                    pattern = re.compile(rf"^[ \t>]*{re.escape(item[1])}[ \t]+{rest}", re.M)
                    if (match := lines.search("glued", pattern, under=True)) is not None:
                        glued.append(lines.take("glued", match))
                at += len(line_text)
        for start, begins, ends in reading.starts:
            # The item's text can open a quote or a list of its own first.
            item = r"(?:(?:[-*+]|\d+\.)[ \t]+|>[ \t]*)*" + (reading.written(reading.text, begins, ends) or "")
            match = lines.search("starts", re.compile(rf"^[ \t>]*{re.escape(start)}\.[ \t]+{item}", re.M))
            starts.append((start.lstrip("0") or "0", lines.take("starts", match) if match else None))
    warnings: list[str] = []
    if folded:
        named = list(dict.fromkeys(quote for quote, _line in folded))
        quoted = ", ".join(quote if len(quote) <= 40 else quote[:37] + "..." for quote in named[:3])
        warnings.append(
            _named_lines(line for _quote, line in folded)
            + f"display formulas print as text: {quoted}{f' and {len(named) - 3} more' if len(named) > 3 else ''}; "
            + "the site typesets $$...$$ only as a block of its own, so give each a blank line above and below, "
            + "with $$ at the start of its line and nothing after the closing $$; in a list item, indent it four "
            + "spaces more than the item's marker"
        )
    if glued:
        warnings.append(
            _named_lines(glued)
            + "a list directly under a line of text prints as that paragraph's text, markers included; "
            + "put a blank line above the list"
        )
    if starts:
        numbers = ", ".join(dict.fromkeys(number for number, _line in starts))
        warnings.append(
            _named_lines(line for _number, line in starts)
            + f"numbered lists that start at {numbers} are numbered from 1 on the site; number each from 1"
        )
    return tuple(warnings)


class _Lines:
    """The lines of a text outside its frontmatter, code and comments, which
    each kind of finding searches in order: each search starts past what the
    kind's last one found."""

    def __init__(self, text: str) -> None:
        # Without a byte-order mark, as published_page reads it: one would hide the frontmatter.
        self._source = text.removeprefix("\ufeff")
        self._at: dict[str, int] = {}
        #: The searches that found nothing from where they started, and would again.
        self._missed: set[tuple[re.Pattern[str], int, bool]] = set()

    @cached_property
    def text(self) -> str:
        """The lines searched, read only when a page has something to find:
        the author's own NUL and \\x01 read as spaces, as :class:`_Layout`
        reads them, and a code span on one line as a :data:`_CODE` for each
        of its characters, which no space in a pattern can take."""

        lines = content_lines(self._source)
        body = frontmatter_end(lines)
        spaces = {ord(_FORMULA): " ", ord(_CODE): " "}
        return "\n".join(
            "" if index < body else _CODE_SPAN.sub(lambda code: _CODE * len(code[0]), line.translate(spaces))
            for index, line in enumerate(lines)
        )

    @cached_property
    def _starts(self) -> list[int]:
        """Where each line of :attr:`text` starts."""

        return [0, *(newline.end() for newline in re.finditer("\n", self.text))]

    @cached_property
    def _written(self) -> list[str]:
        """Each line as written: one under a fence's closing line is under text."""

        return self._source.splitlines()

    @cached_property
    def _headed(self) -> list[bool]:
        """For each line, whether a line of text heads it, with nothing but
        list items between: a paragraph the site prints a glued list in
        starts with one, and a list does not."""

        headed: list[bool] = []
        texted = False
        for line in self._written:
            headed.append(texted)
            if not line.strip(" \t>"):
                texted = False
            elif not _LIST_LINE.match(line):
                texted = True
        return headed

    def search(self, kind: str, pattern: re.Pattern[str], *, under: bool = False) -> re.Match[str] | None:
        """Where ``pattern`` next matches for ``kind``, on a line a line of
        text heads if ``under``, without moving the search on."""

        at = start = self._at.get(kind, 0)
        if (pattern, start, under) in self._missed:
            return None
        while (match := pattern.search(self.text, at)) is not None:
            if not under or self._headed[self._number(match.start()) - 1]:
                return match
            at = match.start() + 1
        self._missed.add((pattern, start, under))
        return None

    def take(self, kind: str, match: re.Match[str], *, end: int | None = None) -> int:
        """Move ``kind``'s search on past ``match``, or to ``end``; the number of its line."""

        self._at[kind] = match.end() if end is None else end
        return self._number(match.start())

    def _number(self, at: int) -> int:
        """The number of the line of :attr:`text` that holds ``at``."""

        return bisect_right(self._starts, at)


def _named_lines(numbers: Iterable[int | None]) -> str:
    """A ``line N: `` or ``lines N, M: `` prefix for ``numbers``, or empty
    when none is known."""

    shown = [str(number) for number in sorted({number for number in numbers if number is not None})]
    return f"{'line' if len(shown) == 1 else 'lines'} {', '.join(shown)}: " if shown else ""


def _written(line: str, formulas: Iterator[str]) -> str:
    """A pattern, as text, for how the printed ``line`` is written: with the
    emphasis, link and escape markup the site drops around its characters,
    the TeX of each formula, from ``formulas``, where :class:`_Layout` marks
    one, and code as :class:`_Lines` reads it. No two parts of the pattern
    can take the same character, so a search that fails does not grow with
    the formulas, code or markup on the line."""

    pattern = ""
    for character in " ".join(line.split())[:30]:
        if character == " ":
            piece, first = r"\s+", ""
        elif character == _FORMULA:
            piece, first = _written_formula(next(formulas, "")), "\\"
        elif character == _CODE:
            piece, first = _WRITTEN_CODE, "`"
        else:
            piece, first = re.escape(character), character
        # What comes before the line can end with a quote's marker.
        pattern += _markup(first if pattern else first + ">") + piece
    return pattern


def _written_formula(tex: str) -> str:
    """A pattern for a formula as written, from the TeX the site's converter gives it."""

    display = tex.startswith("\\[")
    inner = tex.removeprefix("\\[" if display else "\\(").removesuffix("\\]" if display else "\\)")
    opening, closing = (r"(?:\$\$|\\\[)", r"(?:\$\$|\\\])") if display else (r"(?:\$|\\\()", r"(?:\$|\\\))")
    return opening + f"{_TEX_SPACE}?" + _TEX_SPACE.join(map(re.escape, inner.split())) + f"{_TEX_SPACE}?" + closing


#: The space between two pieces of TeX as written, one line break at most,
#: as a formula holds no blank line: in a quote, each line starts with the
#: quote's markers, which the converter drops.
_TEX_SPACE = r"(?:[^\S\n]+(?:\n(?:[^\S\n]|>)*)?|\n(?:[^\S\n]|>)*)"
#: Code as :class:`_Lines` reads it: a span on one line as its :data:`_CODE`
#: characters, all taken at once, one over several as written, and a block,
#: on lines of its own, as nothing.
_WRITTEN_CODE = rf"(?:{_CODE}++|`+[^`]*`+)?"
#: A code span as the site's converter reads one, on one line: it opens at
#: backticks not escaped and closes at as many with none around them.
_CODE_SPAN = re.compile(r"(?<!\\)(`+)(.+?)(?<!`)\1(?!`)")


def _typeset(tex: str) -> re.Pattern[str] | None:
    """A pattern for a display the site typesets, from the TeX its converter
    gives it: written between $$, or \\[ and \\], or as an environment of its
    own. None for an inline formula or an empty display."""

    if not tex.startswith("\\["):
        return None
    inner = tex.removeprefix("\\[").removesuffix("\\]").strip()
    if not inner:
        return None
    # Its first line by the TeX in it: the converter turns a tab into spaces.
    first = r"\s+".join(map(re.escape, inner.splitlines()[0][:30].split()))
    forms = [rf"{_DOLLARS}[\s>]*{first}[\s\S]*?\$\$", rf"\\\[[\s>]*{first}[\s\S]*?\\\]"]
    if environment := re.match(r"\\begin\{([^}\n]*)\}", inner):
        forms.append(first + r"[\s\S]*?\\end\{" + re.escape(environment[1]) + r"\}")
    return re.compile("|".join(forms))


#: The characters of the markup the site prints without: emphasis, escapes,
#: a link's brackets and an autolink's.
_MARKUP = "\\*_`~[]<>"


@lru_cache(maxsize=None)
def _markup(excluded: str) -> str:
    """A pattern for the markup written before a piece of a printed line,
    a link's destination after its text included, with none of ``excluded``:
    what the piece, or the pattern before it, can take."""

    characters = "".join(character for character in _MARKUP if character not in excluded)
    destination = r"\]\([^)\n]*\)|" if "]" in characters else ""
    return f"(?:{destination}[{re.escape(characters)}])*"


class _Layout(HTMLParser):
    """What the site's converter prints of a text, with :data:`_FORMULA` for
    each formula MathJax reads and :data:`_CODE` for each piece of code or
    diagram: the whole text, each paragraph's with where it starts, and each
    numbered list that does not start at 1, with where its first item's text
    starts and ends."""

    def __init__(self) -> None:
        super().__init__(convert_charrefs=True)
        self.text = ""
        #: The TeX of each formula, in order, and where each stands in :attr:`text`.
        self.formulas: list[str] = []
        self.places: list[int] = []
        self.paragraphs: list[tuple[int, str]] = []
        self.starts: list[tuple[str, int, int]] = []
        self._formula: list[str] = []
        self._code: list[str] = []
        self._paragraph: tuple[int, str] | None = None
        #: The numbered list whose first item is being read: its start, and where the item's text starts.
        self._list: tuple[str, int] | None = None

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        classes = (dict(attrs).get("class") or "").split()
        if self._formula:
            self._formula.append(tag)
        elif FORMULA_CLASS in classes:
            self._formula.append(tag)
            self.formulas.append("")
            self.places.append(len(self.text))
            self._add(_FORMULA)
        elif self._code or tag in {"code", "pre"} or "mermaid" in classes:
            if not self._code:
                self._add(_CODE)
            self._code.append(tag)
        elif tag == "p":
            self._paragraph = (len(self.text), "")
        elif tag == "ol" and self._list is None:
            # Compared as text: Python converts no number of more than 4300 digits.
            start = dict(attrs).get("start") or "1"
            if start.isdigit() and (start.lstrip("0") or "0") != "1":
                self._list = (start, len(self.text))

    def handle_endtag(self, tag: str) -> None:
        if tag in self._formula:
            del self._formula[len(self._formula) - 1 - self._formula[::-1].index(tag) :]
        elif tag in self._code:
            del self._code[len(self._code) - 1 - self._code[::-1].index(tag) :]
        elif tag == "p" and self._paragraph is not None:
            self.paragraphs.append(self._paragraph)
            self._paragraph = None
        elif tag in {"li", "ol"} and self._list is not None:
            self.starts.append((*self._list, len(self.text)))
            self._list = None

    def handle_data(self, data: str) -> None:
        if self._formula:
            self.formulas[-1] += data
        elif not self._code:
            self._add(data.replace(_FORMULA, " ").replace(_CODE, " "))

    def written(self, printed: str, start: int, end: int, *, code: bool = True) -> str | None:
        """The pattern of how the first line of ``printed[start:end]`` with
        anything on it, but code unless ``code``, is written, or None when
        none has; ``printed`` is :attr:`text`, or the same with characters
        replaced in place."""

        while start < end:
            stop = printed.find("\n", start, end)
            stop = end if stop < 0 else stop
            line = printed[start:stop]
            if (line if code else line.replace(_CODE, " ")).strip():
                tex = (
                    self.formulas[bisect_left(self.places, start + offset)]
                    for offset, character in enumerate(line)
                    if character == _FORMULA
                )
                return _written(line, tex)
            start = stop + 1
        return None

    def _add(self, data: str) -> None:
        self.text += data
        if self._paragraph is not None:
            self._paragraph = (self._paragraph[0], self._paragraph[1] + data)


def _open_fence_line(text: str, opener: str, *, page: bool) -> int | None:
    """The line of the file ``text`` that opens the fence ``opener`` left open.

    For the whole page the file's own lines are scanned as content() scans
    them, with comments masked in place, so the index is exact; a statement
    or its notes falls back to the last line with the opener's text.
    """

    lines = text.removeprefix("\ufeff").splitlines()
    # The opener comes from published text, which has its comments removed.
    bare = strip_line_comments(opener, False)[0].strip()
    if page:
        start = frontmatter_end(lines)
        if start == len(lines) and (start < 2 or lines[-1].strip() != "---"):
            start = 0
        at = first_unclosed_fence(lines[start:])
        if at is not None and strip_line_comments(lines[start + at], False)[0].strip() == bare:
            return start + at + 1
    numbers = [number for number, line in enumerate(lines, start=1) if strip_line_comments(line, False)[0].strip() == bare]
    return numbers[-1] if numbers else None


#: A command a formula would use to change the formulas around it, or one the
#: site's MathJax turns off; :mod:`~autoform_cli.tex_macros` lists why.
_TEX_DEFINITION = re.compile(
    r"\\("
    + "|".join(
        sorted(
            {"newcommand", "renewcommand", "providecommand", "def", "gdef", "edef", "xdef", "let", "require"}
            | set(NEUTRALISED),
            key=len,
            reverse=True,
        )
    )
    + r")(?![A-Za-z])"
)


def shown_as_typed(text: str, *, page: bool = True) -> str:
    """``text``, Markdown that :func:`publishable_article` reported, published
    as typed: every character escaped in one preformatted block, under a note
    that says why, so none of it becomes markup, a link, or a formula. The
    header that stands for a page's frontmatter is dropped first; with
    ``page``, the result is a whole page under a header of its own.

    Render keeps the title the page's H1 gives, in its header and in the
    navigation, and a statement shown as typed stays in its section with the
    chapter's other statements. A flagged landing page shows only its title
    and opening sentence, as text, above the dashboard."""

    note = (
        '<p class="bp-as-typed-note">autoform render shows this text as typed: it holds markup the site does '
        "not publish. Run <code>autoform check</code> to see what.</p>"
    )
    body = text.removeprefix(PAGE_HEADER)
    block = f'{note}\n<pre class="bp-as-typed">{html.escape(body.strip(chr(10)), quote=False)}</pre>\n'
    return (PAGE_HEADER + "\n" + block) if page else block


#: The schemes a published link may name. One with none is relative, so it
#: stays on the site, or protocol-relative, which a browser opens over http or https.
_LINK_SCHEMES = frozenset({"http", "https", "mailto"})
#: A URL's scheme as a browser reads it, once it has dropped the tabs and
#: line breaks in the URL and the spaces and control characters around it.
_URL_SCHEME = re.compile(r"([A-Za-z][A-Za-z0-9+.-]*):")


def _unsafe_scheme(url: str) -> str | None:
    """The scheme of ``url``, lowercased, unless a published link may name
    it; ``None`` for a URL with none: a relative link, which stays on the
    site, or a protocol-relative one, which a browser opens over http or https.
    Any other, ``javascript:`` and ``data:`` among them, could run script
    on the site's origin or show a page it does not serve."""

    read = re.sub(r"[\t\n\r]", "", url.strip("".join(map(chr, range(0x21)))))
    scheme = _URL_SCHEME.match(read)
    if scheme is None or scheme.group(1).lower() in _LINK_SCHEMES:
        return None
    return scheme.group(1).lower()


#: A ``<`` the site's converter may read as opening a tag.
_TAG_OPENING = re.compile(r"<[A-Za-z]")


def _lines_naming(text: str, patterns: list[re.Pattern[str]]) -> str:
    """A ``line N: `` or ``lines N, M: `` prefix naming the lines of ``text``
    one of ``patterns`` matches: outside code and comments first, a formula
    written as code, ``$`...`$``, counting as outside, and anywhere when that
    finds none; empty when no line has one."""

    def outside(line: str) -> str:
        def kept(code: re.Match[str]) -> str:
            formula = line[code.start() - 1 : code.start()] == "$" == line[code.end() : code.end() + 1]
            return code.group() if formula else ""

        return INLINE_CODE.sub(kept, line)

    shown = [outside(line) for line in content_lines(text)]
    for lines in (shown, text.splitlines()):
        numbers = [str(number) for number, line in enumerate(lines, start=1) if any(p.search(line) for p in patterns)]
        if numbers:
            return f"{'line' if len(numbers) == 1 else 'lines'} {', '.join(numbers)}: "
    return ""


def _named_markup(error: str) -> list[re.Pattern[str]]:
    """Patterns for the markup a :func:`_raw_html_errors` message names."""

    if error.startswith("HTML comments"):
        return [re.compile(re.escape("<!--"))]
    # The names run from the first ": " to the "; " before the fix. A
    # reference is shown with what it reads as, and a long one cut short.
    listed = error.partition(": ")[2]
    listed = listed.removesuffix("; " + _RAW_HTML_FIX) if listed.endswith(_RAW_HTML_FIX) else listed.rpartition("; ")[0]
    names = [name.split(" ")[0].removesuffix("...") for name in listed.split(", ")]
    return [
        re.compile(re.escape(name[:-1]) + "(?![A-Za-z0-9-])", re.IGNORECASE)
        if name.startswith("<") and name.endswith(">") and not name.startswith(("<!", "<?"))
        else re.compile(re.escape(name), re.IGNORECASE)
        for name in names
    ]


def _attribute_errors(text: str, attributes: Iterable[tuple[str, str]]) -> list[str]:
    """Name each attribute list the site's converter applied in ``text``, and
    each code fence's braces that set more than its language, by its line."""

    errors: list[str] = []
    for tag, written in attributes:
        reason = (
            'is not allowed: a code fence may set only its language and options such as title, as in "```lean" '
            'or "```{.lean}"; drop its classes, id, and attributes'
            if tag == "fence"
            else "is not allowed: it would give the text an id, a class, or a style of its own; delete it"
        )
        errors.extend(f"{where}attribute list {shown} {reason}" for where, shown in _attribute_places(text, written))
    return errors


def _attribute_places(text: str, written: str) -> list[tuple[str, str]]:
    """Where in ``text`` an attribute list reading ``written`` is, as a
    ``line N: `` prefix, and the list as it is written there; outside code
    first, and anywhere when it is in none."""

    pattern = re.compile(_ATTRIBUTE_LIST.format(re.escape(written.strip())))
    for lines in (content_lines(text), text.splitlines()):
        places = [
            (f"line {number}: ", found.group()[:80])
            for number, line in enumerate(lines, start=1)
            if (found := pattern.search(line)) is not None
        ]
        if places:
            return places
    return [("", "{" + written.strip()[:78] + "}")]


#: The HTML :func:`publishable_article` converted each piece of the page it
#: read last to, by the piece and the frames :func:`_frames_left` it had, for
#: :func:`layout_warnings`, which reads the same pieces next.
_READ_HTML: dict[tuple[str, int], str] = {}


def _frames_left() -> int:
    """How many more frames the caller's callees can stack before
    RecursionError: the recursion limit less the caller's depth. The site's
    converter swallows some RecursionErrors, so a text nested near the limit
    converts differently with a frame less, and alike with as many."""

    depth = 0
    frame = sys._getframe(1)
    while frame is not None:
        depth += 1
        frame = frame.f_back
    return sys.getrecursionlimit() - depth


def _rendered_article(
    text: str,
) -> tuple[str, list[str], list[tuple[str, str]], str | None, list[str]]:
    """The site's rendering of ``text``, what its renderer passes through
    from ``text`` as raw HTML, each attribute list it applies, the line
    that opens a code fence at the margin still open where ``text`` ends, if
    one is, and the destination of each link definition in it, used or not:
    a page is converted whole, so another text on it may use one. An
    attribute list is given as the element's tag and the list as read; a
    fence's braces that set more than its language count as one, with
    ``fence`` for the tag.

    The renderer reads fences over a whole page before anything else, so a
    fence a piece leaves open is ended by whatever fence comes next on the
    page it is published on, and everything between, the site's own markup
    included, is code; the text after that fence is read anew.

    The renderer stashes raw HTML, character references, and highlighted code
    blocks alike. Code blocks are stashed while fences are read, before any
    raw HTML is, so whatever is stashed after that came from the text itself;
    a reference a browser shows as typed is left out, as is the empty
    placeholder a ``markdown="1"`` box leaves. References by number are cut
    to a length Python converts first, standing for what they did.
    """

    converter = _site_converter()
    parser = converter.parser
    parser.reset()
    converter.highlighted, converter.unclosed, converter.assigned = 0, None, []
    try:
        rendered = parser.convert(_bounded_references(text))
    except BaseException:
        # A conversion that fails midway, as one of a page nested too deep
        # does, leaves the converter unable to read the next text, and reset
        # does not repair it.
        _site_converter.cache_clear()
        raise
    passed = [
        block if isinstance(block, str) else "<element>"
        for block in parser.htmlStash.rawHtmlBlocks[converter.highlighted :]
        if block != ""
    ]
    return rendered, [
        block for block in passed if not (_LOOSE_HTML_ENTITY.fullmatch(block) and not _live_reference(block))
    ], converter.assigned, converter.unclosed, [html.unescape(url) for url, _title in parser.references.values()]


class _SiteConverter:
    """The site's converter, with hooks that record, for the text it is
    converting, how many blocks its fences stashed, the line that opens a
    fence the text leaves open at the margin, and each attribute list it
    applies, for :func:`_rendered_article` to read."""

    def __init__(self) -> None:
        parser = markdown_renderer.Markdown(extensions=list(SITE_EXTENSIONS), extension_configs=SITE_EXTENSION_CONFIGS)
        self.parser = parser
        self.highlighted = 0
        self.unclosed: str | None = None
        self.assigned: list[tuple[str, str]] = []
        fences = parser.preprocessors["fenced_code_block"]
        read_fences = fences.run

        def counted(lines: list[str]) -> list[str]:
            read = read_fences(lines)
            # An indented or quoted fence ends at the first line the site puts
            # after the text, which starts at the margin; one at the margin runs on.
            if fences.fence is not None and not fences.ws_virtual_len and not fences.quote_level:  # type: ignore[attr-defined]
                # Every line after the opener is the open fence's content.
                self.unclosed = lines[len(lines) - len(fences.code) - 1]  # type: ignore[attr-defined]
            self.highlighted = len(parser.htmlStash.rawHtmlBlocks)
            return read

        fences.run = counted  # type: ignore[method-assign]
        attribute_lists = parser.treeprocessors["attr_list"]
        assign = attribute_lists.assign_attrs  # type: ignore[attr-defined]

        def recorded(element: object, written: str, *, strict: bool = False) -> str:
            # A strict list with text it cannot read is left in the text.
            if not (strict and get_attrs_and_remainder(written)[1]):
                self.assigned.append((element.tag, written))  # type: ignore[attr-defined]
            return assign(element, written, strict=strict)

        attribute_lists.assign_attrs = recorded  # type: ignore[attr-defined]
        # A fence's braces are an attribute list too: what they set besides the
        # language lands on the code block's element.
        read_braces = fences.handle_attrs  # type: ignore[attr-defined]

        def braced(match: re.Match[str]) -> bool:
            okay = read_braces(match)
            if okay and (fences.classes or fences.id or fences.attrs):  # type: ignore[attr-defined]
                self.assigned.append(("fence", match.group("attrs")))
            return okay

        fences.handle_attrs = braced  # type: ignore[attr-defined]
        # The site numbers every list from 1; the start it ignores is marked
        # here, for layout_warnings, and changes nothing else.
        parser.parser.blockprocessors["olist"].LAZY_OL = False  # type: ignore[attr-defined]


@lru_cache(maxsize=1)
def _site_converter() -> _SiteConverter:
    """One converter for every text, as :func:`~autoform_cli.markdown.render_html`
    keeps one; :meth:`~markdown.Markdown.reset` clears what a conversion leaves
    behind. Texts are converted one at a time, on one thread."""

    return _SiteConverter()


class _RenderedText(HTMLParser):
    """The text of a rendered article's code, each piece of which shows as
    typed, and where each of its links and images leads, as a browser reads
    it."""

    def __init__(self) -> None:
        super().__init__(convert_charrefs=True)
        self.code: list[str] = []
        self.destinations: list[str] = []
        #: The TeX of each formula the site's MathJax reads.
        self.formulas: list[str] = []
        self._open: list[str] = []
        self._formula: list[str] = []

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        self.destinations.extend(value for name, value in attrs if name in {"href", "src"} and value is not None)
        if tag in {"code", "pre"}:
            if not self._open:
                self.code.append("")
            self._open.append(tag)
        if self._formula or FORMULA_CLASS in (dict(attrs).get("class") or "").split():
            if not self._formula:
                self.formulas.append("")
            self._formula.append(tag)

    def handle_endtag(self, tag: str) -> None:
        if tag in self._open:
            del self._open[len(self._open) - 1 - self._open[::-1].index(tag) :]
        if tag in self._formula:
            del self._formula[len(self._formula) - 1 - self._formula[::-1].index(tag) :]

    def handle_data(self, data: str) -> None:
        if self._open:
            self.code[-1] += data
        if self._formula:
            self.formulas[-1] += data


def _bounded_references(text: str) -> str:
    """``text`` with each character reference by number written in at most
    eight digits, standing for what it did: a number past the last code point
    stands for U+FFFD however long it is, and Python refuses to convert one
    of more than 4300 digits."""

    def bounded(reference: re.Match[str]) -> str:
        if reference[1]:
            return f"&#{reference[1]}{reference[2] if len(reference[2]) <= 6 else 'FFFFFFF'}"
        return f"&#{reference[3] if len(reference[3]) <= 7 else '99999999'}"

    return _NUMERIC_REFERENCE.sub(bounded, text)


def _live_reference(entity: str) -> bool:
    """Whether a browser shows ``entity`` as something other than its text:
    any reference by number does, and a name does when HTML defines it or the
    older name it starts with, as ``&notit;`` starts with ``&not``."""

    return entity.startswith("&#") or html.unescape(entity) != entity


def entity_name(entity: str) -> str:
    """``entity``, cut short when long, and, when it stands for one character,
    that character's code point and name."""

    character = html.unescape(_bounded_references(entity))
    shown = entity if len(entity) <= 40 else f"{entity[:16]}... ({len(entity)} characters)"
    if len(character) != 1:
        return shown
    return f"{shown} (U+{ord(character):04X} {unicodedata.name(character, 'unnamed')})"


__all__ = ["publishable_article", "shown_as_typed"]
