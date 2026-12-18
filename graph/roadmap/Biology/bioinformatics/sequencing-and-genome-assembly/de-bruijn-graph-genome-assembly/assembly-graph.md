# Assembly graph `G(V, E, σ, w)`

A directed multigraph with vertex type `V` and arc type
`E` (`Omnitig.Multigraph`, with the source `src e` and the target `tgt e` of each arc), together
with a string label `label v = σ(v)` over `α` for each vertex and a weight `weight e = w(e)` for
each arc. In the source an arc stands for a suffix–prefix overlap of the labels of its ends and its
weight is the length of the prefix of the label of its source that is not in the overlap; the
structure itself puts no condition on labels or weights.

## Sources

- C. Jain, "Coverage-preserving sparsification of overlap graphs for long-read assembly", Bioinformatics 39(3) (2023), btad124, Section 2.2.
