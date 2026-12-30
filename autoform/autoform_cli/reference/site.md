# The graph's data

`autoform render` turns a blueprint into the data a website reads: a map of the project and a
catalog of its articles. This page says what the data holds. The
[CLI reference](../README.md#publishing) gives the commands,
[the website's README](../../../web/README.md#graph-data) says how ATLAS's website reads the
data, and the [publication contract](runtime-and-publication.md#publication-contract) says
which inputs render refuses and when it replaces an existing output.

## Files render writes

`render` writes these into its output folder, and nothing else:

- `dependencies/map/data/`: the project map, `autoform-project-map/v1`, which a website loads
  one level at a time. `index.json` holds the top level, and `parts/` the levels below it, in
  up to 256 files. `search.json` gives each result's title and Lean names, and
  `relations.json` what each result uses.
- `dependencies/index.json`: the dependency catalog, `autoform-dag-search/v1`: every article,
  with its status, place and route, in reading order, and every dependency.
- `publication.json`: what the data was made from, and the hash of each file
  ([Publication contract](runtime-and-publication.md#publication-contract)).

The data under `dependencies/` is internal, and its schemas may change.

Reading order goes down the folders: each page's articles in the order the page gives them,
then those it leaves out. An article's route is its address in the book of pages that render
once wrote, which the map and the [move ledger](../../../docs/graph/cards.md#move-ledger)
still use. When the ledger's receipt, `build/card-moves.json`, is there, `search.json` also
says where old addresses lead.

## Pages

Render writes no page and copies no file from the blueprint. But `check` and `render` read
every page as the site would show it and warn, by path, about what keeps one from reading as
written ([Validation](validation-and-audit.md#validation)). A link to a hidden path outside
`sources/`, a `published: false` folder or a top-level `templates/` folder keeps only its
text, with a warning, and a page that is not UTF-8 is left out, with a warning.

## MathJax

The articles on a page share one TeX input, so a formula must not change the others. `check`
and `render` warn about a formula that defines a command (`\newcommand`, `\renewcommand`,
`\providecommand`, `\def`, `\gdef`, `\edef`, `\xdef` or `\let`), loads a package
(`\require`), or uses `\label`, `\mmlToken`, `\DeclareMathOperator`, `\mathtoolsset`, or
mathtools' paired-delimiter and tag-form commands.

Only formulas Markdown marks, such as `$...$`, are read.

## Subdirectory projects

Pass a Lake project in a subdirectory, such as `v1/`, as `--lean-root v1` to
`check`, `audit` and `render`; the move ledger stays at the repository's top level.
