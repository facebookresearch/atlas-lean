# Decomposition satisfying the HUB rule

`IsHUBDecomposition R w k` says that `w` is a decomposition of size `k` (`IsDecomposition`)
and

1. for every `i ∈ [1, k]`, the layer `layer R w i` is a disjoint union of bicliques;
2. for every `i ∈ [2, k]` and `j ∈ [1, i - 1]`, two distinct vertices on the same side that
   are twins in `layer R w i` and have a neighbour there (non-isolated twins) are twins in
   `layer R w j`.

## Sources

- R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap digraphs*, arXiv:1504.04616 (2015), Section 3.2.
