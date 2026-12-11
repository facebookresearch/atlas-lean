# Upward label within a number of steps

`T.upLabelWithin k v` lists the labels of the
first `k` edges on the path from `v` up to its root, stopping at the root: it is `[]` when
`k = 0` or `T.parent v = none`, and `a :: T.upLabelWithin k u` for `k + 1` when
`T.parent v = some (u, a)`.

## Sources

- T. Gagie, G. Gourdel and G. Manzini, "Compressing and Indexing Aligned Readsets", arXiv:1809.07320v5 (2021), Section 2.3 (labels of the upward path from a vertex to the root).
