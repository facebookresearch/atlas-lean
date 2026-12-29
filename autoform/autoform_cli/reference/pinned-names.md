# Pinned name lists

A file in `blueprint/libraries/`, such as `mathlib.jsonl`, lists names a library
declares at one pinned revision, so that `check` can warn about a
`mathlib_declaration` it lacks. It earns no credit or status and is never
published. `search --library` reads a [library
index](search.md#searching-a-library-the-project-depends-on) instead.

## Format

A list is a `*.jsonl` file directly in the folder: UTF-8 JSON Lines with a final
newline and no byte-order mark, at most 64 MiB and 1 MiB a line. Each record has
exactly the keys shown. The first line is the header:

```json
{"record":"header","schema":"autoform-pinned-names/v0","generator":"…","lean_toolchain":"…","coverage":"cited","packages":{"mathlib":{"repository":"https://github.com/leanprover-community/mathlib4","revision":"<40 hex>","source_root":"","docs":"https://leanprover-community.github.io/mathlib4_docs/"}}}
```

`coverage` is `cited`; other values are reserved. A package's `repository` is an
https address without `.git` or a final `/`. `source_root`, where module paths
start, is `""` or a relative path ending in `/`, such as core's `src/`. `docs` is
an https address ending in `/`, or null. Each later line names another
declaration:

```json
{"record":"name","name":"Finset.sum_range_succ","package":"mathlib","module":"Mathlib.Algebra.BigOperators.Basic","kind":"theorem","line":1230,"signature":"…","deprecated":null}
```

`kind` is `abbrev`, `axiom`, `class`, `constructor`, `def`, `inductive`,
`instance`, `opaque`, `quot`, `recursor`, `structure` or `theorem`. `line` and
`signature` may be null, and `deprecated` is null or
`{"replacement": name or null}`.

## Warnings

None changes an exit status. A file or header that breaks a rule leaves the list
out, and a bad record is skipped; `check`, `render` and `audit`
(`invalid-pinned-list`) say why. Once a list holds a name, `check` warns about a
`mathlib_declaration` name that no list holds, that two lists pin at different
repositories or revisions, or that is deprecated, and about a `mathlib_file` that
is not the path of the first name's module.
