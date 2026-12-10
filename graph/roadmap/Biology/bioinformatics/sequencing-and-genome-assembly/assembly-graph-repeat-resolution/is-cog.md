# Cluster of orthologous groups

For a simple graph `G` on `V` (in the source, the
symmetric best-hit graph), a subgraph `C` of `G` is a cluster of orthologous groups (COG) when
`Maximal SimpleGraph.Subgraph.IsTriangularlyConnected C` holds, that is, `C` is triangularly
connected and no strictly larger subgraph of `G` is, and `C` contains a triangle: some
`t : Finset V` has `C.spanningCoe.IsNClique 3 t`.

## Sources

- D. M. Kristensen et al., *A low-polynomial algorithm for assembling clusters of orthologous groups from intergenomic symmetric best matches*, Bioinformatics 26 (2010), Section 2.1 (definition of a COG, built from a triangle as a seed, and the theorem on EdgeSearch on maximal triangularly connected subgraphs).
