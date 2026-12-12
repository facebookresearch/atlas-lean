# Horizontal visibility map of a simple polygonal curve

Let $C$ be a simple nonclosed polygonal curve whose distinct vertices have distinct $y$-coordinates, embedded in Chazelle's spherical plane. The horizontal visibility map $V(C)$ is formed by extending from each vertex one horizontal chord in each direction until it meets $C$ again; a chord that reaches Cartesian infinity wraps around the spherical plane until it hits $C$. Conceptually replace $C$ by an infinitesimally thin double boundary and use duplicate vertices and null-length chords at local extrema and endpoints as in the source, so every double-boundary vertex is incident to exactly one chord.

The resulting regions are triangles or trapezoids, allowing collinear boundary edges and empty regions created by null-length chords. Its dual graph has one node for every empty or nonempty region and one edge for every shared chord, including a null-length chord; this graph is a tree, called the visibility tree of $C$.

## Depends on

- [Simple polygons](simple-polygons.md)

## Sources

- B. Chazelle, [“Triangulating a Simple Polygon in Linear Time”](https://www.cs.princeton.edu/~chazelle/pubs/polygon-triang.pdf), *Discrete & Computational Geometry* 6 (1991), 485–524 ([publisher copy](https://link.springer.com/content/pdf/10.1007/BF02574703.pdf)): §2.1, pp. 489–493 (the nonclosed-curve setting, spherical-plane wrapping rule, double boundary, null chords, regions, and visibility tree).
