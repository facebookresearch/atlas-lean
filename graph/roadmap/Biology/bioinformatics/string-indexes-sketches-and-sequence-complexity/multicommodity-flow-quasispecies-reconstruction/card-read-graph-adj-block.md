# A clique has `p q` arcs

The number of arcs of the read graph between two vertices of
`block A m i w` is `p * q`, for the numbers `p` of reads of `A i` and `q` of reads of `A (i + 1)`
in the block.

## Sources

- Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm" (for every bipartite clique `K_{p,q}`, `p q` edges in `G` are replaced by `p + q` edges in `H`).
