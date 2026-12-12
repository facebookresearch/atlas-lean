# XBWT of an edge-labelled forest

`T.IsXBWT L` holds when `L` is obtained by listing all
vertices of `T`, each exactly once, in nondecreasing order of their upward labels for the
lexicographic order on `List α` (a proper prefix comes first; ties in any order), and
concatenating, for each vertex in this order, a list of its outgoing labels (in any order).

## Sources

- T. Gagie, G. Gourdel and G. Manzini, "Compressing and Indexing Aligned Readsets", arXiv:1809.07320v5 (2021), Section 2.3 (vertices sorted by the labels of their upward paths, ties broken arbitrarily, listing the labels on the outgoing edges of each vertex).
