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

- [Boundary integral as a sum over triangles](boundary-integral-as-a-sum-over-triangles.md): for a fixed interior pole choose the triangulation so exactly one triangle contains it in its interior and no subdivision edge passes through it. For a pole outside the filled set, every triangle misses it.
- [Argument principle on a piecewise-smooth Jordan contour](../../isolated-singularities-laurent-series-and-residues/argument-principle/argument-principle-on-a-piecewise-smooth-jordan-contour.md): use its winding-number interpretation on each triangle separately. By Proposition 6.2 the reciprocal integral divided by $2\pi i$ is the net change of argument in turns. The three counterclockwise sides wind once about an interior point and zero times about an exterior point.

## Expansion

Attach the triangulation of a general closed polygonal set with no subdivision edge through the chosen interior point used in §6.2, Corollary 6.3, printed p. 58.

## Sources

- David R. Wilkins, *Course 214: Functions of a Complex Variable*, Trinity College Dublin, Second Semester 2008, [§6.2, “Winding Numbers and Path Integrals”](https://www.maths.tcd.ie/~dwilkins/Courses/214/214S6_0708.pdf#page=3), Corollary 6.3, printed p. 58, following Proposition 6.2 on pp. 57–58.

## Related topics

- [Triangulation theorem for simple polygons](../../../../../ComputerScience/computational-geometry/polygons-and-triangulations/triangulation-theorem-for-simple-polygons.md): the simple-polygon triangulation theorem does not cover arbitrary closed polygonal sets or ensure that a chosen point avoids edges.
- [Analytic grid index equals discrete cell multiplicity](../../admissible-grid/part-05/has-discrete-residue-formula-2.md): for a finite square-grid filling the normalized kernel integral agrees with the cell-selection indicator everywhere off the reduced boundary, including on internal grid seams.
- [Winding index vanishes outside the selected grid region](../../admissible-grid/part-05/index-eq-zero-of-not-mem-region.md): a grid contour has zero index outside the cell union.
- [Rectangle integral of the Cauchy kernel at an interior point](../../contour-integrals-over-rectangles/boundary-integral-of-bounds-inv-sub-eq-t-2.md): a single positively oriented rectangle gives the interior value.
- [Cauchy kernel with the pole outside a rectangle](../../contour-integrals-over-rectangles/boundary-integral-inv-sub-eq-zero-of-not.md): a single rectangular carrier gives the exterior value.
