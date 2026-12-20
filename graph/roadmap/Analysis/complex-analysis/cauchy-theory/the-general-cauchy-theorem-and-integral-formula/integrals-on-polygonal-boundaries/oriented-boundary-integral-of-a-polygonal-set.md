# Oriented boundary integral of a polygonal set

A closed polygonal set is a closed bounded set $X\subset\mathbb C$ such that $X=\overline{\operatorname{int}X}$ and $\partial X$ is a finite union of straight segments. Subdivide its boundary into nondegenerate edges meeting only at shared endpoints. Direct each edge from $a$ to $b$ with the interior locally on its left: for interior points $z$ sufficiently close to the midpoint, $\operatorname{Im}((z-a)/(b-a))>0$.

For a continuous function $f:\partial X\to\mathbb C$, its oriented boundary integral is the sum of the integrals on these directed edges:

$$
\int_{\partial X} f(z)\,dz
=\sum_{a\to b}\int_0^1 f\bigl(a+t(b-a)\bigr)(b-a)\,dt.
$$

## Depends on

- [Closure of a subset](../../../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md): the closed polygonal set equals the closure of its interior.
- [Interior of a subset](../../../../../Topology/topological-spaces/open-and-closed-sets/interior-of-subset.md): the interior specifies the filled side.
- [Boundary of a subset](../../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md): the boundary is partitioned into edges.
- [Closed segment in the plane](../../../../../GraphTheory/planar-graphs-and-minors/straight-line-planar-drawings/segment.md): identify the complex plane with the real plane and use the affine segment from $a$ to $b$.
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md): the integrand is continuous on the boundary.
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md): each edge uses the oriented real parameter integral.

## Sources

- David R. Wilkins, *Course 214: Functions of a Complex Variable*, Trinity College Dublin, Second Semester 2008, [§4.2, “Path Integrals and Boundaries”](https://www.maths.tcd.ie/~dwilkins/Courses/214/214S4_0708.pdf#page=5), definitions of a closed polygonal set, its directed edges and the boundary integral, printed p. 46; for the segment integral see §4.1, p. 45.

## Related topics

- [Is Polygon Region](../../../../../ComputerScience/computational-geometry/polygons-and-triangulations/is-polygon-region.md): a region bounded by one simple polygon is a more restrictive setting.
- [Contour integral over a rectilinear cycle](../../contour-integrals-over-rectangles/integral.md): rectilinear cycles instead pack the contour into a formal sum of rectangles.
