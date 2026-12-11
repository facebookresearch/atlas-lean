# Every triangle lies in exactly one COG

For a simple graph `G` on a finite vertex type
`V` and a triangle `t` of `G` (`G.IsNClique 3 t`), there is exactly one subgraph `C` of `G`
such that `IsCOG G C` and `t` is a triangle of `C` (`C.spanningCoe.IsNClique 3 t`).

## Sources

- D. M. Kristensen et al., *A low-polynomial algorithm for assembling clusters of orthologous groups from intergenomic symmetric best matches*, Bioinformatics 26 (2010), Section 2.1 (proof of the theorem on EdgeSearch, Statement 2: each triangle belongs to a single output subgraph).
