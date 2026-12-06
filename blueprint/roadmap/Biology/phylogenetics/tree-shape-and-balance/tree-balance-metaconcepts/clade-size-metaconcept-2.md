# Clade Size Metaconcept

For each positive leaf count, the clade size sequence lists all internal-vertex
descendant-leaf counts in ascending order, preserving multiplicities. For arbitrary
`f : RealGeTwo → ℝ`, its first-order metaconcept is a statistic on isomorphism classes,
equal both to the internal-vertex sum and to the sum over this sequence. Its binary version
is `binaryStatistic`. At one leaf the tree has one vertex and both sums are empty and zero.
Finiteness is explicit in the vertex type `Fin vertexCount`. Two-positivity is the separate
property `TwoPositive`; order properties use the subtype order on `RealGeTwo`, and convexity
and concavity are understood on the real interval `[2, ∞)`.

## Sources

- M. Fischer, T. N. Hamann, K. Wicke, "Metaconcepts of rooted tree balance", Bulletin of Mathematical Biology 87(9) (2025), 134, Section 2.1 (pp. 3–4), clade size sequence (p. 7), order-one metaconcept with `c = 2` (p. 8), and 2-positive functions (p. 9), https://doi.org/10.1007/s11538-025-01509-y.
