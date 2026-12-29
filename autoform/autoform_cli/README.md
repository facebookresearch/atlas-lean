# Blueprint format and CLI

Autoform helps you plan mathematics to formalize in Lean. You write the plan, a *blueprint*,
as Markdown pages: each page describes a result and links to the results it needs. With the
commands below you check that blueprint, find the results that are ready to state or prove,
and build a website from it.

## Articles and containment

Each Markdown file below `blueprint/roadmap/` is an *article*, one node of a graph. A
folder's `README.md` is an article too, and contains the others in that folder. Links under
set headings say which results its statement needs, and which only its proof needs.
[Blueprint format](reference/blueprint-format.md) shows how to write one.

## Assertions and derived status

The page holds the mathematics. What someone has checked about it, such as its Lean name and
whether it is proved, goes in its [annotation](reference/links.md), JSON in `blueprint/links/`.
Autoform works out the rest from the graph, such as what is ready to prove:
[Assertions and derived status](reference/blueprint-format.md#assertions-and-derived-status).

## Commands

Run the examples from the root of a project that keeps its blueprint in `blueprint/`, with
`autoform` on your `PATH`. ATLAS-Lean keeps its own in
[`graph/`](../../docs/graph/README.md), so there write `graph` for `blueprint`.
[Contracts](#contracts) links the pages that give the rules and output formats. Every
invocation on those pages and this one is parse-checked.

Autoform also takes a contributor's steps on ATLAS-Lean, such as claiming a task, handing it
in or reviewing a pull request. [The workflow](../../docs/contributing/workflow.md#commands)
lists those commands and says how to install Autoform. `autoform --help` lists every command.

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

To preview work in progress, start at `render` and leave out `--require-declarations`. It
then only warns about a Lean name that does not exist yet, where `check --lean-root .` fails.

[The published site](reference/site.md) says what `render` publishes, and
[the website's README](../../web/README.md#graph-data) how ATLAS's website reads it.

### check

Check that the blueprint is a valid graph and, with `--lean-root`, that every Lean name in
it exists:

```bash
autoform check blueprint --lean-root .
```

`check` looks names up only in the project's own Lean files, not in Mathlib or other
dependencies under `.lake`, and fails on one it does not find. For a name under one of the
project's own types, the error gives that type's `path:line`
([The Lean index](reference/validation-and-audit.md#the-lean-index)). For any other, a note
at the end of the output says where a shared library's declaration belongs instead: in the
article's implementation note.

It also warns about a shared library's declaration that
[cites a source](reference/search.md#citing-declarations) an unproved article reaches, a
library index it cannot read or parse, a library with such a declaration that fails
verification against its checkout, and Lake files it cannot use. These warnings do not
change the exit status.

`--no-site-warnings` leaves the site's page warnings to a `render` that runs
next ([Validation](reference/validation-and-audit.md#validation)).

### audit and coverage

```bash
autoform audit blueprint --lean-root .
```

`audit` checks what `check` does not: each article's statement, sources and recorded facts,
the [coverage](reference/blueprint-format.md#coverage) table and, with `--lean-root`, the
Lean declarations the articles name
([Audit contract](reference/validation-and-audit.md#audit-contract)). It is read-only and
offline. Pass `--json` for stable machine-readable output. A nonzero exit status means at
least one finding; [warnings](reference/validation-and-audit.md#warnings) never change it.

### task

See what is ready to state or prove, and what one article still needs (`autoform work`, the
former name, still works):

```bash
autoform task list .
autoform task list . --json
autoform task nodes . --json
autoform task context chapter/result . --json
```

`task list` returns only what can be done now: the
[formalizable leaves](reference/blueprint-format.md#assertions-and-derived-status) whose next
statement or proof phase is unblocked, by the rule behind the derived `can_state` and
`can_prove` states and the site's Next up card (see
[Open statements](reference/open-statements.md#open-statements)). To see what blocks an
article, use `task context`, which takes its path-derived node ID or its `article_id`
([Task list and context](reference/work.md#task-list-and-context)). `task nodes` lists the
pages still to break down ([Task nodes](reference/work.md#task-nodes)).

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

`autoform move blueprint OLD NEW` renames an article, or a folder article with its folder,
and rewrites each link and annotation the graph reads that names its path; its `article_id`
stays. `OLD` and `NEW` are paths to its file from the current folder, such as
`blueprint/roadmap/chapter/result.md`; a folder article's file is its `README.md`.
`--dry-run` prints the plan and writes nothing (`--json`:
[`autoform-move-plan/v1`](reference/blueprint-format.md)).

A refusal exits 2 and changes nothing. One reason to refuse is a claim, someone's hold on
work in progress: `claims-public.json.gz` lists the node ID or `article_id` of an article
the move would change. `--claims DIR_OR_URL` says where that file is, by default on the
branch `public-claims` of ATLAS-Lean's GitHub repository. `--allow-claimed` moves anyway,
for the claim's holder or a maintainer. If the file cannot be read, the move goes ahead with
claims unchecked; one over an hour old is still used. Both warn, and other warnings name
what the move leaves for you to check.

### render

Build the site source, with links to Lean declarations at the current commit:

```bash
autoform render blueprint --output site-src --lean-root . --require-declarations
```

`render` never changes the blueprint. Once the roadmap has articles, the landing page
combines the mathematical reader and dependency map in one full-page client.
[The published site](reference/site.md#rendered-pages) gives the rest.

`--ileans DIR` names a Lean build's `lib/lean` directory, such as
`.lake/build/lib/lean`. Each name in a statement's Lean then links the
declaration Lean resolved it to: a project's as above, and a constant of a
package Mathlib's documentation covers to its page there. A file without usable
`.ilean` data, or a declaration that data shows to be older than the source,
links as without the option, with a warning. An edit the data cannot show, such
as to an `open` line, is not caught, so build first.

## Contracts

Each page gives the rules and output formats for one area:

- [Blueprint format](reference/blueprint-format.md): articles, their facts, derived status,
  and the coverage contract.
- [Validation and audit](reference/validation-and-audit.md): what `check` and `audit` refuse
  or warn about.
- [Search](reference/search.md): `autoform search`, searching a library the project depends
  on, and a library declaration that cites a source.
- [Pinned name lists](reference/pinned-names.md): a library's names at a pinned revision, and
  what `check` warns about them.
- [Annotations](reference/links.md): the literature-links annotations in `blueprint/links/`
  that carry articles' facts.
- [Open statements](reference/open-statements.md): letting a theorem's statement land before
  its proof, and results that rest on such a statement.
- [Task lists](reference/work.md): the results ready to state or prove, one article's
  context, and the pages still to break down.
- [The published site](reference/site.md): what render writes and publishes, MathJax, and
  subdirectory projects.
- [Runtime and publication](reference/runtime-and-publication.md): the graph as Python code
  reads it, and what `render` refuses, records and replaces.
