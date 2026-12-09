# Calculus of real differential forms up to a smooth boundary

Real differential forms on
a smooth positive-dimensional manifold with smooth boundary: coefficient continuity is
relative, and `C¹` means local restriction of ambient `C¹` functions.
These definitions are independent of smooth boundary coordinates and give the usual interior
notions. For a `C¹` form `α = ∑_I a_I du_I`, the coordinate formula
`dα = ∑_{I,j} (∂ⱼ a_I) duⱼ ∧ du_I` is extension-independent, agrees in every chart, and defines
a continuous form, the only continuous form that agrees with it at every interior point.
The trace restricts the alternating functional to the boundary tangent subspace, preserves degree,
and discards wedges containing the normal differential. No differentiable zero extension is assumed.

Mathlib's half-space has normal coordinate `0`; permuting coordinates gives Sjamaar's
last-coordinate convention. `NeZero n` is the positive-dimension condition for this model.

## Sources

- R. Sjamaar, *Manifolds and Differential Forms*, revised 2017, https://pi.math.cornell.edu/~sjamaar/manifolds/manifold.pdf: Definition 7.16, Theorem 7.14 and Example 7.15 (forms as alternating maps on tangent spaces and their coordinate expansion), §7.1 (the exterior derivative through local representatives, for smooth forms on manifolds without boundary) and §9.1 (the half-space, boundary points and the tangent space to the boundary). The source does not prove the clauses on continuous and `C¹` forms up to the boundary (their chart independence and interior forms), the extension independence, chart agreement, continuity and interior uniqueness of the exterior derivative of a `C¹` form on a manifold with boundary, or the trace clauses. Provenance: Tau Ceti differential-geometry roadmap, §5.1, revision 8cc2f79f60ebc394160c214a3d0abd16c3c0aff9, DifferentialGeometry/README.md.
