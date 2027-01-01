# Pseudotriangulations of a planar point set

A *pseudotriangle* is a [simple polygon](simple-polygons.md), together with its interior, that has exactly three interior angles smaller than $\pi$ and no interior angle equal to $\pi$. The vertices with these three angles are its *corners*.

Let $S \subset \mathbb R^2$ be a finite set of at least three points, [no three on a line](../../../Geometry/discrete-geometry/part-01/convex-and-general-position-of-point-sets/non-trilinear.md). A *pseudotriangulation* of $S$ is a finite set of pseudotriangles with vertices in $S$ such that

- their interiors are pairwise disjoint, and their union is the [convex hull](../convex-hull-algorithms/convex-hull-of-a-finite-planar-point-set.md) of $S$;
- every point of $S$ is a vertex of each of the pseudotriangles that contain it.

Its *edges* are the sides of its pseudotriangles. It is *pointed* at $v \in S$ if two edges that are consecutive in the circular order around $v$ enclose an angle greater than $\pi$, where the part of the plane outside the convex hull counts as well. It is *pointed* if it is pointed at every point of $S$.

The [triangulations](../delaunay-triangulations/delaunay-triangulation.md) of $S$ are the pseudotriangulations in which every pseudotriangle is a triangle. Every pseudotriangulation is pointed at the vertices of the convex hull.

## Depends on

- [Simple polygons](simple-polygons.md)
- [Sets with no three collinear points](../../../Geometry/discrete-geometry/part-01/convex-and-general-position-of-point-sets/non-trilinear.md)
- [Convex hull of a finite planar point set](../convex-hull-algorithms/convex-hull-of-a-finite-planar-point-set.md)
- [Delaunay triangulation](../delaunay-triangulations/delaunay-triangulation.md)

## Proof depends on

None.

## Expansion

First compare the definition with Section 2.1 of G. Rote, F. Santos and I. Streinu, *Pseudo-triangulations: a survey*, Contemporary Mathematics 453 (2008) (not read; unverified).

## Related topics

- [Edge and face counts for pseudotriangulations](edge-and-face-counts-for-pseudotriangulations.md)
- [Pseudotriangulations with the fewest edges](minimum-edge-pseudotriangulations.md)

## Sources

- These standard notions are defined here in the form that the linked pages use.
