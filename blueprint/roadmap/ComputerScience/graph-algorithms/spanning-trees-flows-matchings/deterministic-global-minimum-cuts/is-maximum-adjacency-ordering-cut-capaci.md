# Maximum adjacency equals maximum prefix weight for graph cuts

Let `V` be a finite
vertex type with decidable equality, `order : Fin (n + 2) ≃ V` an ordering of its vertices and
`w` a symmetric, nonnegative real weight matrix (zero for missing edges; parallel edge weights
are added). For the cut capacity of `w`, `order` is maximum adjacency with pair `pendent` if and
only if `pendent` is its penultimate and last vertex, in that order, and at every step `i`,
`order i` has at least as much total weight to the vertices strictly before `i` as each
`order j` with `i ≤ j`. Diagonal weights are ignored, the first vertex is arbitrary, and ties
are allowed. This is Stoer and Wagner's `MinimumCutPhase` (*A Simple Min-Cut Algorithm*, §2).
