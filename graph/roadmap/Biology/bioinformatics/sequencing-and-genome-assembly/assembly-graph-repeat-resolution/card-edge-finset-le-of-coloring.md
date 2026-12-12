# Edge count of a graph with small color classes

Let `G` be a simple graph on a finite
vertex type `V` with a proper coloring `c` by a finite type of colors `ι`, and suppose each
color class `{v | c v = i}` has at most `p` vertices. Then `G` has at most
`(Fintype.card ι).choose 2 * p ^ 2` edges.

## Sources

- D. M. Kristensen et al., *A low-polynomial algorithm for assembling clusters of orthologous groups from intergenomic symmetric best matches*, Bioinformatics 26 (2010), Section 2.1 (the number of edges of the `g`-partite SymBets graph grows as `O(g ^ 2)`).
