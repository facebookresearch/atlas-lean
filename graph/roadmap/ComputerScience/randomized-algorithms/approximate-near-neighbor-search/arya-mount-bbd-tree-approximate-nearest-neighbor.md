# Arya–Mount–Netanyahu–Silverman–Wu approximate nearest neighbours in fixed dimension

A linear-size balanced box-decomposition tree answers (1 + epsilon)-approximate nearest neighbour queries in fixed dimension in logarithmic time, for every epsilon above zero chosen at query time.

**Theorem (Arya, Mount, Netanyahu, Silverman and Wu, 1998).** Let $d \ge 1$ and let $\|\cdot\|$ be a Minkowski norm $\|\cdot\|_p$ on $\mathbb{R}^d$ with $1 \le p \le \infty$. The model is the real RAM with unit-cost arithmetic and comparisons, in which the distance between two points of $\mathbb{R}^d$ (or its $p$-th power, which suffices for comparisons) is computed in $O(d)$ time. Let $P \subset \mathbb{R}^d$ be a set of $n \ge 2$ points (for $n = 1$ the unique point is returned in $O(d)$ time). In $O(dn \log n)$ time one can build a data structure of size $O(dn)$, not depending on any approximation parameter, such that for every query point $q \in \mathbb{R}^d$ and every $\varepsilon > 0$ given with the query, a point $p \in P$ with $\|q - p\| \le (1 + \varepsilon) \min_{p' \in P} \|q - p'\|$ is reported in $O(c_{d,\varepsilon} \log n)$ time, where $c_{d,\varepsilon} \le d \lceil 1 + 6d/\varepsilon \rceil^{d}$.

## Expansion

The balanced box-decomposition (BBD) tree is a binary tree whose nodes are cells, each a box or the difference of two nested boxes, produced by alternating *fair splits* (by a hyperplane through the midpoint of a longest side) and *shrinks* (separating an inner box); it has $O(n)$ nodes, depth $O(\log n)$, leaves containing at most one data point, and cells of bounded aspect ratio, and it is built in $O(dn \log n)$ time. A query first descends to the leaf containing $q$ in $O(d \log n)$ time and then performs a priority search: it visits leaf cells in increasing order of their distance from $q$, using a priority queue keyed by cell distance and incremental distance updates so that each tree node costs $O(1)$ plus queue operations, keeps the closest data point found, at distance $r_{\mathrm{best}}$, and stops when the next cell is farther than $r_{\mathrm{best}}/(1 + \varepsilon)$.

Correctness: on stopping, every unvisited point is farther than $r_{\mathrm{best}}/(1 + \varepsilon)$. Accounting: every visited leaf except the last meets the ball of radius $r_{\mathrm{best}}$ around $q$ and, because the search has not stopped, has diameter at least of order $\varepsilon\, r_{\mathrm{best}}/d$; by the bounded aspect ratio a packing argument bounds the number of such leaves by $\lceil 1 + 6d/\varepsilon \rceil^d$. Each leaf visit costs $O(d)$ for the distance computation plus $O(\log n)$ for the priority queue and the internal nodes traversed, which gives the stated $O(c_{d,\varepsilon} \log n)$ bound.

Key unstated prerequisites needed before this node is ready for formalization:

- Balanced box-decomposition trees: fair splits, shrinks, logarithmic depth and bounded aspect ratio of cells
- Packing lemmas for disjoint cells of bounded aspect ratio meeting a ball
- Priority search over a spatial decomposition with incremental distance computation
- Minkowski norms and comparison of $p$-th powers of distances

## Depends on

- [Approximate near-neighbour problem](approximate-near-neighbor-problem.md)
- [Packing lemma for quadtree cells](../../computational-geometry/well-separated-pair-decompositions/packing-lemma-for-quadtree-cells.md)

## Proof depends on

- [Approximate near-neighbour problem](approximate-near-neighbor-problem.md)
- [Packing lemma for quadtree cells](../../computational-geometry/well-separated-pair-decompositions/packing-lemma-for-quadtree-cells.md)

## Sources

- S. Arya, D. M. Mount, N. S. Netanyahu, R. Silverman and A. Y. Wu, "An optimal algorithm for approximate nearest neighbor searching in fixed dimensions", *Journal of the ACM* 45(6) (1998), 891–923, [https://doi.org/10.1145/293347.293348](https://doi.org/10.1145/293347.293348) (main theorem, stated in the abstract).
