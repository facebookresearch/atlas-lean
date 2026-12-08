# Existence of Delaunay triangulations

Let `P` be a set of `n ≥ 3` points in the plane,
not all on one line, in general position: no three points of `P` are collinear and no four are
cocircular. Then `P` has a Delaunay triangulation, a triangulation of `P` (`isTriangulation`)
every one of whose triangles has an empty circumcircle (`isDelaunay`).

The cited sources give existence only under this general-position assumption, via the Voronoi
dual. Finiteness is the `List`/`Finset` cardinality setup shared with the convex-hull
prerequisite, and nondegeneracy is nonzero signed area (`planarTurn`).

## Sources

- Geometric Algorithms, Utrecht University, 2023, "Delaunay triangulations", https://ics-websites.science.uu.nl/docs/vakken/ga/2023/slides/slides9.pdf, slide 22, the empty circle property characterizing Delaunay triangulations; D. M. Mount, CMSC 754: Computational Geometry, Spring 2020, Lecture 12, https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf, the circumcircle property.
