# Edge-labelled forest

A forest on the vertex type `V` with edges labelled in `α`:
`parent v` is `none` when `v` is a root and `some (u, a)` when `v` is a child of `u` along an edge
labelled `a`, and `depth` drops by one from each child to its parent.

## Sources

- T. Gagie, G. Gourdel and G. Manzini, "Compressing and Indexing Aligned Readsets", arXiv:1809.07320v5 (2021), Section 2.3 (directed edge-labelled trees and forests).
