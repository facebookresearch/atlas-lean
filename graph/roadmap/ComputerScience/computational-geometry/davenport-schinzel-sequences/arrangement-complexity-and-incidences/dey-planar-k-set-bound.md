# Dey's bound for planar k-sets

Every set of n points in general position in the plane has O(n k^{1/3}) k-sets, uniformly in n and k; dually, the j-level of a simple arrangement of n lines has O(n (j+1)^{1/3}) vertices.

**Theorem (Dey, 1998).** There is an absolute constant $C$ such that the following holds. Let $n \ge 2$ and let $P$ be a set of $n$ points in the plane, no three collinear. For $1 \le k \le n - 1$, a *$k$-set* of $P$ is a set $S \subseteq P$ with $|S| = k$ and $S = P \cap h$ for some open half-plane $h$. The number of $k$-sets of $P$ is at most $C\, n\, k^{1/3}$. Dually, let $\mathcal{L}$ be a set of $n \ge 2$ non-vertical lines, no two parallel and no three through a common point, and define the *level* of a point as the number of lines of $\mathcal{L}$ lying strictly below it. Every vertex of $\mathcal{A}(\mathcal{L})$ has level $j$ for some $0 \le j \le n - 2$, and for each such $j$ at most $C\, n\, (j + 1)^{1/3}$ vertices have level $j$.

## Expansion

*Reduction to $j$-edges.* A *$j$-edge* of $P$ is an ordered pair $(p, q)$ of distinct points with exactly $j$ points of $P$ strictly to the right of the directed line $pq$; let $e_j$ be their number. In general position the number of $k$-sets equals $e_{k-1}$, by rotating a separating line until it passes through one point of $S$ and one point of $P \setminus S$. Under point–line duality $p \mapsto p^* : y = p_x x - p_y$, which preserves above/below between points and lines, the lines of $\mathcal{L}$ are the duals of a point set with no three collinear and no two on a vertical line. A vertex $p^* \cap q^*$ has level $j$ exactly when $j$ points lie strictly above the line $pq$, which gives one $j$-edge, so the number of level-$j$ vertices is at most $e_j$.

*Bounding $e_j$.* Dey decomposes the $j$-edges into convex chains, obtained by rotating a directed line around the points of $P$, and proves that the segments of the $j$-edges have $O(n(j + 1))$ crossing pairs. Let $E \ge e_j/2$ be the number of distinct segments, a straight-line drawing of a simple graph on $n$ vertices. If $E < 4n$ then $e_j < 8n$. Otherwise the crossing lemma gives at least $E^3/(64 n^2)$ crossings, so $E^3/(64 n^2) \le c\, n (j + 1)$ and $E \le (64c)^{1/3} n (j + 1)^{1/3}$. In both cases $e_j = O(n (j + 1)^{1/3})$, and with $j = k - 1$ this gives the bound on $k$-sets.

Key unstated prerequisites needed before this node is ready for formalization:

- $k$-sets, $j$-edges and the identity between the number of $k$-sets and of $(k - 1)$-edges for points in general position
- Point–line duality and its correspondence between levels of vertices and side counts of spanning lines
- Dey's convex-chain decomposition of $j$-edges and the resulting $O(n(j + 1))$ bound on their crossings
- The crossing lemma ($E \ge 4V$ implies at least $E^3/(64 V^2)$ crossings), with the sparse case $E < 4V$ treated separately

## Depends on

- [Arrangement of lines](../../arrangements-and-duality/arrangement-of-lines.md)
- [Point–line duality](../../arrangements-and-duality/point-line-duality.md)

## Proof depends on

- [Arrangement of lines](../../arrangements-and-duality/arrangement-of-lines.md)
- [Point–line duality](../../arrangements-and-duality/point-line-duality.md)
- [Crossing Number](../../../../Geometry/discrete-geometry/part-04/rich-lines-and-the-szemer-di-trotter-bound/crossing-number.md)
- [Crossing Number bound of normalization](../../../../Geometry/discrete-geometry/part-04/rich-lines-and-the-szemer-di-trotter-bound/crossing-number-bound-of-normalization.md)

## Sources

- T. K. Dey, "Improved bounds for planar k-sets and related problems", *Discrete & Computational Geometry* 19 (1998), 373–382, [https://doi.org/10.1007/pl00009354](https://doi.org/10.1007/pl00009354) (main theorem).
