# Pseudotriangulations and pointedness

Let $S$ be a set of $n\ge 3$ points in the plane in general position, meaning no three are collinear. A *pseudotriangle* is a simple polygon with exactly three interior angles less than $\pi$; every other interior angle is greater than $\pi$. In particular, a triangle is a pseudotriangle.

A *pseudotriangulation of $S$* is a connected straight-line plane graph with vertex set exactly $S$, whose unbounded face has boundary $\partial\operatorname{conv}(S)$ and whose bounded faces are the interiors of pseudotriangles. The edges meet only at common endpoints. The bounded faces, with their boundaries, subdivide $\operatorname{conv}(S)$.

A vertex is *pointed* if some sector between consecutive incident edges in cyclic order has angle greater than $\pi$. Include the sector of the unbounded face when a vertex is on the hull. Equivalently, the rays of its incident edges lie in an open half-plane bounded by a line through the vertex. At most one sector at a vertex is greater than $\pi$, since its sectors sum to $2\pi$. In particular, every hull vertex is pointed: its bounded sectors lie in the hull's interior angle, and its exterior sector is reflex. A pseudotriangulation is *pointed* if every vertex is pointed.

## Depends on

- [Sets with no three collinear points](../../part-01/convex-and-general-position-of-point-sets/non-trilinear.md)
- [Straight-line planar graph (with the embedding fixed)](../../../../GraphTheory/planar-graphs-and-minors/straight-line-planar-drawings/is-planar.md)
- [Simple polygons](../../../../ComputerScience/computational-geometry/polygons-and-triangulations/simple-polygons.md)
- [Convex hull of a finite planar point set](../../../../ComputerScience/computational-geometry/convex-hull-algorithms/convex-hull-of-a-finite-planar-point-set.md)

## Proof depends on

No additional result is needed for the definitions.

## Sources

- G. Rote, F. Santos and I. Streinu, [*Pseudo-Triangulations — A Survey*](https://arxiv.org/pdf/math/0612672), arXiv:math/0612672v2, §2.1, pp. 4–5: plane graphs, pseudotriangles, pointedness and pseudotriangulations of a point set.
