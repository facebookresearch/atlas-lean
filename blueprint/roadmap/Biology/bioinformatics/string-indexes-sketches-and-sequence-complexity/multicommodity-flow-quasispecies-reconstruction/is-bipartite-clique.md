# Bipartite clique

A finite set `C` of read-graph vertices is a bipartite clique at stage
`i` when every vertex of `C` is a read of `A i` or of `A (i + 1)`, and every vertex of `C` in
`A i` has an arc to every vertex of `C` in `A (i + 1)`.

## Sources

- Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm" (bipartite cliques `C ⊆ V_i ∪ V_{i+1}` of `G`).
