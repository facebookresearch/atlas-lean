# Lookup1

`lookup1 i t`: element at 1-based index `i` (root = 1, left child
holds even indices, right child odd ones). Argument order `(i, t)`
differs from the book/Isabelle `(t, i)`. A missing tree position
returns `none`. On a Braun tree, the occupied positions are precisely
`1` through `numNodes t`. The book/Isabelle version returns `'a`
(total, arbitrary at a missing position) — see `list_eq_map_lookup1`
for the (11.2) rendering. On a non-Braun tree an index can address a
node that is not at that list position (see `lookup1_list`, which
needs `braun`).
