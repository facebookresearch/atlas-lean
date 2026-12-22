# Blueprint format and CLI

The Autoform CLI validates and publishes the multilevel dependency graph in
`blueprint/roadmap/`. The Markdown book is the graph.

## Articles and containment

See [Blueprint format](reference/blueprint-format.md).

## Assertions and derived status

See [Blueprint format](reference/blueprint-format.md#assertions-and-derived-status).

## Commands

This section gives the main commands' synopses and [Contracts](#contracts) the
rest, and every invocation in both is parse-checked.

Commands are written as they appear on `PATH` with this package installed.

`autoform --version` prints the installed version, followed by the commit of
the checkout it runs from, as in `autoform 0.7.0 (745a88599469)`.

### Publishing

Publishing a project runs three steps in order:

```bash
autoform check blueprint --lean-root .
autoform render blueprint \
  --output site-src --lean-root . --require-declarations
uv run --with mkdocs --with mkdocs-material --with mkdocs-literate-nav \
  --with pymdown-extensions mkdocs build --strict
```

Drop `--require-declarations` when reviewing work in progress, where a
statement may name a Lean declaration that does not exist yet.

[The published site](reference/site.md) says what `render` publishes.

### check

Validate structure and, with `--lean-root`, that every `lean:` name exists:

```bash
autoform check blueprint --lean-root .
```

`check` resolves names only in the project's own Lean files, not in Mathlib or
other dependencies under `.lake`. A name not found, unless the error gives its
type's `path:line` ([Validation](reference/validation-and-audit.md#validation)),
adds a note at the end of the output: a shared library's declaration belongs in
the article's implementation note. It also warns about a shared library's
declaration that [cites a source](reference/search.md#citing-declarations) an
unproved article reaches, a library index it cannot read or parse, a library
with such a declaration that fails verification against its checkout, and Lake
files it cannot use. None changes the exit status.

`--no-site-warnings` leaves the site's page warnings to a `render` that runs
next ([Validation](reference/validation-and-audit.md#validation)).

### audit and coverage

```bash
autoform audit blueprint --lean-root .
```

`audit` adds deterministic completeness, provenance,
[coverage](reference/blueprint-format.md#coverage), checked-fact,
and optional Lean-target checks ([Audit contract](reference/validation-and-audit.md#audit-contract)).
It is read-only and offline. Pass `--json` for stable machine-readable output.
A nonzero exit status means at least one finding;
[warnings](reference/validation-and-audit.md#warnings) never change it.

### work

Inspect the current Markdown-derived formalization frontier:

```bash
autoform work list .
autoform work list . --json
autoform work nodes . --json
autoform work context chapter/result . --json
```

`work list` returns the formalizable leaves whose next statement or proof phase
is unblocked, by the rule behind the derived `can_state` and `can_prove` states
and the site's Next up card (see [Open
statements](reference/open-statements.md#open-statements)). `work nodes` lists
the pages still to break down ([Work nodes](reference/work.md#work-nodes)).

`work context` takes the path-derived node ID or an `article_id` ([Work list and
context](reference/work.md#work-list-and-context)).

### search

Before adding an article or a Lean helper, check the blueprint for its result:

```bash
autoform search . "separating hyperplane" --lean-root .
autoform search . "non-ambiguous" --lean-root . --json --limit 20
autoform search blueprint "interlacing"
```

`search` takes the project or blueprint directory, then one quoted query; both
are required. A query that starts with `-` goes last, after `--`. It exits 0
with or without hits ([search contract](reference/search.md#search-contract)).

### move

`autoform move blueprint OLD NEW` renames an article, or a folder article with
its folder, and rewrites each link and annotation the graph reads that names
its path; its `article_id` stays. A refusal exits 2 changing nothing, as does a
claim on what it changes: a node or article ID that `claims-public.json.gz`
lists (`--claims DIR_OR_URL`, by default the branch `public-claims`), unless
`--allow-claimed`, for the claim's holder or a maintainer. A file it cannot
read is skipped, and one over an hour old is still used, with a warning;
warnings also name what it leaves to check. `--dry-run` prints the plan
(`--json`: `autoform-move-plan/v1`).

### render

Build the site source, with links to Lean declarations at the current commit:

```bash
autoform render blueprint --output site-src --lean-root . --require-declarations
```

`render` never writes into the vault. Once the roadmap has articles, the landing
page combines the mathematical reader and dependency map in one full-page
client. [The published site](reference/site.md#rendered-pages) gives the rest.

`--ileans DIR` names a Lean build's `lib/lean` directory, such as
`.lake/build/lib/lean`. Each name in a statement's Lean then links the
declaration Lean resolved it to: a project's as above, and a constant of a
package Mathlib's documentation covers to its page there. A file without usable
`.ilean` data, or a declaration that data shows to be older than the source,
links as without the option, with a warning. An edit the data cannot show, such
as to an `open` line, is not caught, so build first.

`--dependencies-from-lean` says that the Lean wrote the `## Depends on` and
`## Proof depends on` sections of every article with a Lean declaration, the
project's or Mathlib's, as ATLAS's `sync_wiki.py lean-facts` does on a build's
checkout, Mathlib's with `--registry`. The map then says where each link comes
from, by where its two ends are declared: compiled between two of the project's
declarations, bridge from one of them to a Mathlib declaration, and mathlib
between two Mathlib declarations. Any other link, such as one an article without
a Lean declaration records by hand, is planned. Without the option every link
is planned, and the map's files are as before.

## Contracts

Each area's contract has its own page:

- [Blueprint format](reference/blueprint-format.md): articles, their facts, derived status, and the coverage contract.
- [Validation and audit](reference/validation-and-audit.md): what `check` and `audit` refuse or warn about.
- [Search](reference/search.md): `autoform search`, searching a library the project depends on, and a library declaration that cites a source.
- [Pinned name lists](reference/pinned-names.md): a library's names at a pinned revision, and what `check` warns about them.
- [Annotations](reference/links.md): the literature-links annotations in `blueprint/links/` that carry articles' facts.
- [Open statements](reference/open-statements.md): conditional results and the open-statement policy.
- [Work](reference/work.md): the frontier, an article's context, and the pages still to break down.
- [The published site](reference/site.md): what render writes and publishes, MathJax, and subdirectory projects.
- [Runtime and publication](reference/runtime-and-publication.md): the in-memory runtime projection and the published site.
