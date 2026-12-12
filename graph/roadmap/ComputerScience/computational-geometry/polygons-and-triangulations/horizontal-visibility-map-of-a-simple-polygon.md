# Horizontal visibility map of a simple polygon

For a simple polygonal curve $C$ whose distinct vertices have distinct $y$-coordinates, the horizontal visibility map $V(C)$ is the subdivision obtained by extending from each vertex one horizontal chord in each direction until it next meets $C$. Its regions are triangles or trapezoids, allowing collinear boundary edges, and their adjacency graph across chords is a tree. For a simple polygon, a triangulation can be derived from this map in linear time.

## Depends on

- [Simple polygons](simple-polygons.md)

## Sources

- B. Chazelle, [“Triangulating a Simple Polygon in Linear Time”](https://link.springer.com/content/pdf/10.1007/BF02574703.pdf), *Discrete & Computational Geometry* 6 (1991), 485–524: §1, pp. 486–487 (the trapezoidal decomposition and its linear-time conversion to a triangulation), and §2.1, pp. 489–493 (the visibility map and its dual tree).
