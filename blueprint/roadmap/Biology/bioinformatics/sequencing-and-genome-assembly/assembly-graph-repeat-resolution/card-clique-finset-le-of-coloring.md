# Clique count of a graph with small color classes

Let `G` be a simple graph on a finite
vertex type `V` with a proper coloring `c` by a finite type of colors `ι`, and suppose each
color class `{v | c v = i}` has at most `p` vertices. Then for every `k`, the number of cliques
of `G` with `k` vertices is at most `(Fintype.card ι).choose k * p ^ k`.

## Sources

- D. M. Kristensen et al., *A low-polynomial algorithm for assembling clusters of orthologous groups from intergenomic symmetric best matches*, Bioinformatics 26 (2010), Section 2.1 (the numbers of edges and triangles of the `g`-partite SymBets graph grow as `O(g ^ 2)` and `O(g ^ 3)`).
