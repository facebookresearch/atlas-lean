# Triangularly connected subgraph

A subgraph `C` of a simple graph `G` is triangularly
connected when `C` is connected and, for any two distinct edges `e` and `e'` of `C`, there are
a natural number `k` and a triangle-path `T : Fin (k + 1) → Finset V` in `C.spanningCoe` (the
graph on `V` whose edges are the edges of `C`) with `IsEdgeOn (T 0) e` and
`IsEdgeOn (T (Fin.last k)) e'`. As in Mathlib, a connected subgraph has at least one vertex.

## Sources

- D. M. Kristensen et al., *A low-polynomial algorithm for assembling clusters of orthologous groups from intergenomic symmetric best matches*, Bioinformatics 26 (2010), Section 2.1 (definition of a triangularly connected subgraph).
