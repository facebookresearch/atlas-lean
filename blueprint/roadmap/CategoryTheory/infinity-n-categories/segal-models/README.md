# Complete n-fold Segal spaces

The one-fold case is a [complete Segal space](../../infinity-categories/models/complete-segal-presentations.md). For finite $n>1$, a complete $n$-fold Segal space uses a diagram of spaces indexed by $n$ simplicial coordinates. The indices describe strings of composable cells, not the dimensions of simplices inside the value spaces.

- [Complete multi-fold Segal model structures](multi-fold-segal-models.md) is a reading direction for the maps imposing these conditions, the diagram model structures on which the localization starts, and the role of the localization in defining weak equivalences.

## What the directions record

In two directions, write the diagram as $X_{p,q}$. The space $X_{0,0}$ records objects, $X_{1,0}$ records arrows, and $X_{1,1}$ records 2-cells. Restricting along the two endpoints in the second coordinate shows the source and target arrows of a 2-cell. The Segal map in bidegree $(1,2)$ describes vertical composition of 2-cells between parallel arrows, while the map in bidegree $(2,1)$ describes their horizontal pasting along composable arrows. In the [example with functors and natural transformations](../README.md#a-noninvertible-two-cell), the two vertical faces give the parallel functors and vertical composition composes components. In higher dimensions, the degree with $i$ leading ones and trailing zeros plays the role of the space of $i$-cells. The value spaces themselves still carry higher homotopy: $n$ is the [invertibility cutoff](../README.md), not a limit on the homotopy dimensions.

## Why n-fold is not just n-uple

Segal conditions describe composition in each direction. Completeness in a direction relates equivalence arrows in that slice to paths in its object space. A complete $n$-uple Segal space imposes both conditions separately in all directions, but can still have distinct horizontal and vertical arrows on the boundary of a square. A globular model instead describes a 2-cell between parallel 1-cells with common endpoints. For $n=2$, essential constancy requires each degeneracy map $X_{0,0}\to X_{0,q}$ to be a weak equivalence: once the first coordinate is zero there is no independent vertical arrow at an object. In general, after the first zero coordinate, the remaining coordinates carry no additional data up to equivalence. Essential constancy constrains the boundary of a 2-cell; it does not require the 2-cell to be invertible.

The [diagram model structures](../../../Topology/homotopical-algebra/model-category-development/diagram-models-realization.md) supply the underlying homotopy theory of diagrams. The [localization](../../../Topology/homotopical-algebra/model-category-development/left-bousfield-localization.md) then imposes three separate tests on fibrant diagrams: Segal comparison, completeness and essential constancy. The model-structure article above names the actual testing maps; for the levelwise versus localized distinction in the one-fold case, start with the [walking-isomorphism collapse](../../infinity-categories/models/complete-segal-presentations.md#levelwise-and-localized-weak-equivalences).

## Sources

- [*(Op)lax natural transformations, twisted quantum field theories, and “even higher” Morita categories*](https://doi.org/10.1016/j.aim.2016.11.014), Theo Johnson-Freyd and Claudia Scheimbauer, Definitions 2.6–2.7 and Appendix A, especially Example A.10, for the n-uple/fold distinction and the localization.
- [*A model for the homotopy theory of homotopy theory*](https://doi.org/10.1090/S0002-9947-00-02653-2), Charles Rezk, Sections 4–6, for the one-fold Segal and completeness tests.
- [*On the Unicity of the Theory of Higher Categories*](https://arxiv.org/abs/1112.0040), Clark Barwick and Christopher Schommer-Pries, §§13–14, for the recognition of complete Segal $\Theta_n$-spaces and $n$-fold complete Segal spaces as presentations of the same theory.
