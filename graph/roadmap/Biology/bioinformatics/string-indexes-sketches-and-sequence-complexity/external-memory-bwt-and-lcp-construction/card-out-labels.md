# Number of outgoing labels

The cardinality of `T.outLabels v` is the number of children
of `v`, the vertices `c` with `(T.parent c).map Prod.fst = some v`.

## Sources

- T. Gagie, G. Gourdel and G. Manzini, "Compressing and Indexing Aligned Readsets", arXiv:1809.07320v5 (2021), Section 2.3 (one outgoing label for each edge).
