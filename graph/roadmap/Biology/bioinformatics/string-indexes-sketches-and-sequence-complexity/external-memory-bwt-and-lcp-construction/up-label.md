# Upward label of a vertex

`T.upLabel v = T.upLabelWithin (T.depth v) v`; by
`upLabel_eq_cons` and `upLabel_eq_nil` it is the word read on the path from `v` up to its root,
starting with the label of the edge into `v`.

## Sources

- T. Gagie, G. Gourdel and G. Manzini, "Compressing and Indexing Aligned Readsets", arXiv:1809.07320v5 (2021), Section 2.3 (the string spelling the labels in the upward path from each vertex to the root).
