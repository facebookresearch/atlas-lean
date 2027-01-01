# Plane graph of a pseudotriangulation

Let $S$ consist of $n\ge 3$ points in the plane, no three collinear. In a pseudotriangulation of $S$, take all the polygon sides as closed straight edges, counting a side shared by two pseudotriangles only once.

These edges form a connected simple plane graph with vertex set $S$. They include every side of the convex hull of $S$. The bounded faces are exactly the interiors of the pseudotriangles, and the unbounded face is the exterior of the convex hull.

## Depends on

- [Pseudotriangulations of a planar point set](pseudotriangulations-of-a-planar-point-set.md)
- [Straight-line planar graph](../../../GraphTheory/planar-graphs-and-minors/straight-line-planar-drawings/is-planar.md)
- [Convex hull of a finite planar point set](../convex-hull-algorithms/convex-hull-of-a-finite-planar-point-set.md)

## Proof depends on

- [Jordan curve theorem for polygons](jordan-curve-theorem-for-polygons.md)

## Expansion

Separate the possible intersections of two sides, connectivity of the union of the polygon boundaries, and identification of the components of its complement. Include the case of a single tile.

## Sources

Derived here from the covering and incidence conditions in the definition of a pseudotriangulation.
