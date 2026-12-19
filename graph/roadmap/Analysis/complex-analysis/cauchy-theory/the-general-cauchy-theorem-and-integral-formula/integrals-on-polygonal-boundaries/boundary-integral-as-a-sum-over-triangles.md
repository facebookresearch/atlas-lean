# Boundary integral as a sum over triangles

Let $T_1,\ldots,T_r$ be distinct closed nondegenerate triangles in $\mathbb C$. Assume every pair is disjoint or meets in a vertex of both or a full edge of both. Write $X=\bigcup_{j=1}^r T_j$, and take $f$ complex-valued and continuous on the union of the triangle boundaries, including their shared edges.

With each triangle boundary traversed counterclockwise and each boundary edge of $X$ directed with its interior on the left,

$$
\int_{\partial X} f(z)\,dz
=\sum_{j=1}^r\int_{\partial T_j} f(z)\,dz.
$$

## Depends on

- [Oriented boundary integral of a polygonal set](oriented-boundary-integral-of-a-polygonal-set.md): each boundary carries the interior-left orientation.
- [Convex hull of a finite planar point set](../../../../../ComputerScience/computational-geometry/convex-hull-algorithms/convex-hull-of-a-finite-planar-point-set.md): each closed triangle is the convex hull of three noncollinear points of the complex plane.
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md): continuity is needed on the edges where the integrals are taken.

## Proof depends on

- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md): use the affine parametrizations of the two directions of a common edge; substituting $1-t$ in one and reversing the tangent vector gives equal integrals with opposite signs.
- [Oriented triangle area](../../../../../Geometry/discrete-geometry/part-01/convex-and-general-position-of-point-sets/oriented-triangle-area.md): counterclockwise vertex order puts the triangle interior to the left of each directed edge.

## Expansion

Attach the edge-incidence argument identifying the edges belonging to just one triangle with the oriented boundary of the union in §4.2, Proposition 4.3, printed p. 47.

## Sources

- David R. Wilkins, *Course 214: Functions of a Complex Variable*, Trinity College Dublin, Second Semester 2008, [§4.2, “Path Integrals and Boundaries”](https://www.maths.tcd.ie/~dwilkins/Courses/214/214S4_0708.pdf#page=6), definition of regular intersection and Proposition 4.3, printed p. 47; segment reversal at the end of §4.1, p. 45.
- Pinned Mathlib: [curveIntegral_segment](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/CurveIntegral/Basic.lean#L306 "curveIntegral_segment") gives the affine segment integral, and [curveIntegral_symm](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/CurveIntegral/Basic.lean#L217 "curveIntegral_symm") gives its sign under path reversal.

## Related topics

- [Boundary integral is additive under a coordinate cut](../../../../not-yet-classified/admissible-grid/part-01/boundary-integral-rectangle-of-box-split.md): a split of an axis-aligned box gives a rectangular cancellation formula.
- [Discrete Stokes equality for a finite grid filling](../../../../not-yet-classified/admissible-grid/part-10/to-cycle-integral-eq-reduced-integral.md): the sum of selected square-cell boundary integrals equals the reduced edge integral after internal edges cancel; it does not cover arbitrary triangles.
