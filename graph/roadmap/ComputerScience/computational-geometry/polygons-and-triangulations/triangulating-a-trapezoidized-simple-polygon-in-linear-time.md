# Triangulating a trapezoidized simple polygon in linear time

Let $P$ be a simple polygon with $n$ vertices together with a *horizontal trapezoidization*: a minimal set of trapezoids with pairwise disjoint interiors whose union is $P$, each with two horizontal parallel sides, where a triangle counts as a degenerate trapezoid, every nonhorizontal side lies on an edge of $P$, and every horizontal side passes through a vertex of $P$.

A triangulation of $P$ can be computed from this trapezoidization in $O(n)$ steps. The algorithm inserts diagonals across suitable trapezoids to split $P$ into *unimonotone* polygons. Here a polygon $Q$ is unimonotone when some edge $Q_iQ_{i+1}$ joins its vertices of maximum and minimum $y$-coordinate and the remaining vertices $Q_{i+2},\ldots,Q_{i-1}$ occur in nondecreasing or nonincreasing order of $y$. These pieces are then triangulated in linear total time: Fournier and Montuno triangulate each one by repeatedly cutting off a convex vertex other than the two ends of the edge joining its extreme vertices (Algorithm 3 and Theorem 2, pp. 160–161). The linked ear lemma states this step for monotone mountains, with the roles of $x$ and $y$ exchanged, strictly monotone coordinates, all other vertices strictly on one side of the base, and at least four vertices; a triangle piece needs no diagonal.

## Depends on

- [Diagonals and triangulations of a simple polygon](diagonals-and-triangulations-of-a-simple-polygon.md)

## Proof depends on

- [A diagonal splits a simple polygon into two simple polygons](a-diagonal-splits-a-simple-polygon-into-two-simple-polygons.md)
- [A convex vertex of a monotone mountain cuts off an ear](a-convex-vertex-of-a-monotone-mountain-cuts-off-an-ear.md)

## Sources

- A. Fournier and D. Y. Montuno, [“Triangulating Simple Polygons and Equivalent Problems”](https://doi.org/10.1145/357337.357341), *ACM Transactions on Graphics* 3(2) (1984), 153–174: §2, p. 154 (horizontal trapezoidization); Algorithm 2, pp. 158–160 (unimonotone decomposition); Algorithm 3 and Theorem 2, pp. 160–161 (triangulating a unimonotone polygon); and Theorem 3, p. 161 (triangulating a trapezoidized polygon in $O(n)$ steps).
- B. Chazelle, [“Triangulating a Simple Polygon in Linear Time”](https://www.cs.princeton.edu/~chazelle/pubs/polygon-triang.pdf), *Discrete & Computational Geometry* 6 (1991), 485–524 ([publisher copy](https://link.springer.com/content/pdf/10.1007/BF02574703.pdf)): pp. 486 and 521 (using the linear-time conversion from a horizontal visibility map to a triangulation).
