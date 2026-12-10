# Prepending an arc to a path

Let `f` be a flow graph, let `u, v` be vertices and let `Q`
be a nonempty list such that `u :: v :: Q` is a path of `f`. Then prepending the arc `(u, v)`
to the path `v :: Q` lowers its excess flow by `inflow f v - f u v`.

## Sources

- Shahbaz Khan, Milla Kortelainen, Manuel Cáceres, Lucia Williams, Alexandru I. Tomescu, "Safety and Completeness in Flow Decompositions for RNA Assembly", arXiv:2201.10372, Section 3, Lemma 1.
