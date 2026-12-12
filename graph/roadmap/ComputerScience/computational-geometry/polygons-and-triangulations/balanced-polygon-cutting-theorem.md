# Balanced polygon-cutting theorem

Let $P$ be a simple polygon with $N \ge 4$ vertices $v_1,\ldots,v_N$ in boundary order, no two with the same $x$-coordinate, each assigned a weight $c_i \in \{0,1\}$, and let $C(P)=\sum_i c_i>2$. Two edges of $P$ are *vertically related* when some line segment parallel to the $y$-axis intersects both edges without intersecting any other edge of $P$. Suppose the input includes a doubly linked list $L_P$ of the boundary, a doubly linked list $L_H$ of the vertices sorted by $x$-coordinate, and the list $L_V$ of vertically related pairs of edges. In $O(N)$ time one can find two vertices $v_i,v_j$ such that the segment $v_iv_j$ lies entirely inside $P$ and partitions it into two simple polygons $P_1,P_2$. Assign $v_i$ and $v_j$ weight zero in both pieces and retain every other vertex weight; then the pieces can be named so that

$$C(P_1) \le C(P_2) \le \frac{2C(P)}{3}.$$

## Depends on

- [Simple polygons](simple-polygons.md)

## Sources

- B. Chazelle, [“A Theorem on Polygon Cutting with Applications”](https://www.cs.princeton.edu/~chazelle/pubs/TheoremPolygCut.pdf), *23rd Annual Symposium on Foundations of Computer Science* (1982), 339–349 ([publisher page](https://wpcms.computer.org/csdl/proceedings-article/sfcs/1982/04568409/12OmNvSbBqS)): Theorem 1, pp. 339–340 (the hypotheses, precomputed lists, weighted cut, and endpoint-weight convention).
