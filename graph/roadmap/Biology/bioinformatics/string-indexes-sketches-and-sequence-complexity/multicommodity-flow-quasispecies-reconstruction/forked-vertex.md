# Forked-graph vertices

`ForkedVertex A m` has a vertex `base x` for each read-graph vertex
`x` and a fork vertex `fork i w hw` for each stage `i < m` and each overlap word
`w ∈ blockKeys A m i`.

## Sources

- Skums et al. (2013), doi:10.1186/1471-2105-14-S9-S2, Methods, "AmpMCF algorithm", Figure 1 (a new fork vertex for each bipartite clique).
