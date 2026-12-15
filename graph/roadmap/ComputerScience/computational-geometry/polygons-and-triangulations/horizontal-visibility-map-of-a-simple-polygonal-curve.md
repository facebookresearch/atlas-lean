# Horizontal visibility map of a simple polygonal curve

Let $C$ be a simple nonclosed polygonal curve whose distinct vertices have distinct $y$-coordinates. Chazelle's *spherical plane* is the product $[-\infty,+\infty]^2$ with the identifications

$$(-\infty,y)=(+\infty,y),\qquad (x,-\infty)=(-x,-\infty),\qquad (x,+\infty)=(-x,+\infty).$$

Embed $C$ in this plane. The horizontal visibility map $V(C)$ is formed by extending from each vertex one horizontal chord in each direction until it meets $C$ again; by the first identification, a chord that reaches Cartesian infinity re-enters at the same height and continues until it hits $C$.

Conceptually replace $C$ by an infinitesimally thin double boundary $\partial C$. A vertex that is not a local $y$-extremum gives two companion vertices, one on each side of $\partial C$. A local extremum that is not an endpoint gives four vertices: two companion pairs of adjacent duplicates, one pair on each side, with the pair on the inside of the turn spanning a chord of null length. Each endpoint gives two companion vertices, which are also duplicates. With these conventions every double-boundary vertex is incident to exactly one chord.

The resulting regions are triangles or trapezoids, allowing collinear boundary edges and empty regions created by null-length chords. Its dual graph has one node for every empty or nonempty region and one edge for every shared chord, including a null-length chord; this graph is a tree, called the visibility tree of $C$.

The map just described is the original, or *unaugmented*, visibility map. An *augmented* visibility map is obtained by adding horizontal chords whose endpoints are nonvertex points of $\partial C$; every vertex of $\partial C$ already has an incident chord.

## Depends on

- [Simple polygons](simple-polygons.md)

## Sources

- B. Chazelle, [“Triangulating a Simple Polygon in Linear Time”](https://www.cs.princeton.edu/~chazelle/pubs/polygon-triang.pdf), *Discrete & Computational Geometry* 6 (1991), 485–524 ([publisher copy](https://link.springer.com/content/pdf/10.1007/BF02574703.pdf)): §2.1, pp. 489–493 (the nonclosed-curve setting, spherical-plane wrapping rule, double boundary, null chords, regions, and visibility tree); §2.2, p. 493 (the original and augmented visibility maps).
