# Cauchy kernel on a polygonal boundary

Let $X\subset\mathbb C$ be a closed polygonal set. Orient each boundary edge so that the interior of $X$ is locally on its left. If $w\notin\partial X$, then

$$
\int_{\partial X}\frac{dz}{z-w}=
\begin{cases}
2\pi i,&w\in\operatorname{int}X,\\
0,&w\in\mathbb C\setminus X.
\end{cases}
$$

The second case includes points in holes of $X$; there is no asserted value on a boundary edge or vertex.

## Depends on

- [Oriented boundary integral of a polygonal set](oriented-boundary-integral-of-a-polygonal-set.md): the integral sums all the oriented boundary edges.
- [Interior of a subset](../../../../../Topology/topological-spaces/open-and-closed-sets/interior-of-subset.md): the nonzero case requires membership in the interior of the filled set.

## Proof depends on

- [Boundary integral as a sum over triangles](boundary-integral-as-a-sum-over-triangles.md): sum the kernel integrals over a triangulation whose edges avoid the chosen point.
- [Argument principle on a piecewise-smooth Jordan contour](../../argument-principle/argument-principle-on-a-piecewise-smooth-jordan-contour.md): for a counterclockwise triangle and the affine function $z\mapsto z-w$, its logarithmic derivative is the kernel: the normalized integral counts one zero if $w$ lies inside, none outside.

## Expansion

Attach the triangulation of a general closed polygonal set with no subdivision edge through the chosen interior point used in §6.2, Corollary 6.3, printed p. 58.

## Sources

- David R. Wilkins, *Course 214: Functions of a Complex Variable*, Trinity College Dublin, Second Semester 2008, [§6.2, “Winding Numbers and Path Integrals”](https://www.maths.tcd.ie/~dwilkins/Courses/214/214S6_0708.pdf#page=3), Corollary 6.3, printed p. 58, following Proposition 6.2 on pp. 57–58.

## Related topics

- [Triangulation theorem for simple polygons](../../../../../ComputerScience/computational-geometry/polygons-and-triangulations/triangulation-theorem-for-simple-polygons.md): the simple-polygon triangulation theorem does not cover arbitrary closed polygonal sets or ensure that a chosen point avoids edges.
- [Grid index equals cell selection at an interior point](../../../../not-yet-classified/admissible-grid/part-09/to-cycle-index-eq-cell-coeff-of-mem-cell.md): the index of a square-grid filling is computed at a point in a cell interior.
- [Winding index vanishes outside the selected grid region](../../../../not-yet-classified/admissible-grid/part-05/index-eq-zero-of-not-mem-region.md): a grid contour has zero index outside the cell union.
- [Rectangle integral of the Cauchy kernel at an interior point](../../contour-integrals-over-rectangles/boundary-integral-of-bounds-inv-sub-eq-t-2.md): a single positively oriented rectangle gives the interior value.
