# Chazelle's deterministic linear-time polygon triangulation

Given a simple polygon with $n$ vertices in cyclic order, Chazelle's deterministic algorithm computes its horizontal visibility map, and hence a triangulation, in $O(n)$ time. The operation-counting model used in the paper stores the input edges in boundary order in a read-only table or doubly linked list, charges its constant-size pointer and geometric tests constant time, and handles coordinate degeneracies by symbolic perturbation.

## Depends on

- [Diagonals and triangulations of a simple polygon](diagonals-and-triangulations-of-a-simple-polygon.md)
- [Horizontal visibility map of a simple polygonal curve](horizontal-visibility-map-of-a-simple-polygon.md)

## Proof depends on

- [Triangulating a trapezoidized simple polygon in linear time](triangulating-a-trapezoidized-simple-polygon-in-linear-time.md)
- [Balanced polygon-cutting theorem](balanced-polygon-cutting-theorem.md)
- [Conformal visibility submaps](conformal-visibility-submaps.md)
- [Lipton–Tarjan planar separator theorem](lipton-tarjan-planar-separator-theorem.md)

## Sources

- B. Chazelle, [“Triangulating a Simple Polygon in Linear Time”](https://www.cs.princeton.edu/~chazelle/pubs/polygon-triang.pdf), *Discrete & Computational Geometry* 6 (1991), 485–524 ([publisher copy](https://link.springer.com/content/pdf/10.1007/BF02574703.pdf)): §1, pp. 485–489 (deterministic linear-time claim and algorithm outline); §2.4, pp. 497–499 (input representation and constant-time navigation); §2, p. 489 (symbolic perturbation); and Theorem 4.3, p. 521 (the linear-time visibility map and triangulation).
