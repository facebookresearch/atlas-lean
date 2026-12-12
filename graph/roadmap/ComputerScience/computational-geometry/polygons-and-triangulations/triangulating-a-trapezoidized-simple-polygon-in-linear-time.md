# Triangulating a trapezoidized simple polygon in linear time

Let $P$ be a simple polygon with $n$ vertices together with its horizontal trapezoidization. A triangulation of $P$ can be computed from this trapezoidization in $O(n)$ steps: diagonals across suitable trapezoids split $P$ into polygons that are monotone with respect to the $y$-axis in the source's sense, and those polygons are then triangulated in linear total time.

## Depends on

- [Diagonals and triangulations of a simple polygon](diagonals-and-triangulations-of-a-simple-polygon.md)

## Sources

- A. Fournier and D. Y. Montuno, [“Triangulating Simple Polygons and Equivalent Problems”](https://doi.org/10.1145/357337.357341), *ACM Transactions on Graphics* 3(2) (1984), 153–174: Algorithm 2, pp. 159–161, and Theorem 3, p. 161 (triangulating a trapezoidized polygon in $O(n)$ steps).
- B. Chazelle, [“Triangulating a Simple Polygon in Linear Time”](https://www.cs.princeton.edu/~chazelle/pubs/polygon-triang.pdf), *Discrete & Computational Geometry* 6 (1991), 485–524 ([publisher copy](https://link.springer.com/content/pdf/10.1007/BF02574703.pdf)): pp. 486 and 521 (using the linear-time conversion from a horizontal visibility map to a triangulation).
