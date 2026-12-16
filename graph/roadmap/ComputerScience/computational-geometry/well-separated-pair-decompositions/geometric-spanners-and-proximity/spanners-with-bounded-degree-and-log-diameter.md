# Arya–Das–Mount–Salowe–Smid spanners of bounded degree and logarithmic diameter

Every point set in fixed dimension has, for each stretch factor above one, a spanner of bounded degree in which every pair is joined by a spanner path with logarithmically many edges, computable in n log n time; the weight can be kept within a log-squared factor of the minimum spanning tree.

**Theorem (Arya, Das, Mount, Salowe and Smid, 1995).** Let $d \ge 1$ and $t > 1$ be fixed. For a graph $G$ on a finite set $P \subset \mathbb{R}^d$ with Euclidean edge lengths, its *spanner diameter* is the least integer $D$ such that every two points of $P$ are joined by a path of length at most $t$ times their distance with at most $D$ edges. There are constants $c(d, t)$ and $C(d, t)$ such that every set $P$ of $n \ge 2$ points in $\mathbb{R}^d$ has a $t$-spanner (i) of maximum degree at most $c(d, t)$ and spanner diameter at most $C(d, t) \log n$ (Theorem 9), and (ii) of maximum degree at most $c(d, t)$, spanner diameter at most $C(d, t)\log n$ and total edge length at most $C(d, t) \log^2 n$ times the length of a Euclidean minimum spanning tree of $P$ (Theorem 11). Each can be constructed in $O(n \log n)$ time and $O(n)$ space.

The same paper gives further trade-offs (for instance, $O(n)$ edges with spanner diameter $\alpha(n) + 2$, and constant weight with bounded degree) that are not part of this statement. In the conference paper the constructions behind (i) and (ii) are described in outline, with details deferred to the full version.

## Expansion

Start from a fair split tree and its well-separated pair decomposition, which gives a spanner with $O(n)$ edges. The new *dumbbell tree* decomposition splits the well-separated pairs into a constant number of hierarchically organized families, so that the spanner is the union of a constant number of trees of bounded degree and every spanner path is the tree path between two leaves of one of them. To obtain logarithmic spanner diameter with bounded degree, each tree is layered using Frederickson's topology trees and representatives are assigned so that each point is used a constant number of times, mimicking a bounded-degree skip list on a line. For the weight, the sum of the diameters of the boxes in one layer is $O(\log n)$ times the minimum spanning tree weight, and there are $O(\log n)$ layers.

Key unstated prerequisites needed before this node is ready for formalization:

- Fair split trees and well-separated pair decompositions
- The dumbbell tree decomposition of well-separated pairs into a constant number of trees
- Topology trees and bounded-degree layering of a tree
- Weight bounds for edge sets with the gap property

## Depends on

- [Geometric spanner](../geometric-spanner.md)

## Proof depends on

- [Geometric spanner](../geometric-spanner.md)
- [Existence of linear-size well-separated pair decompositions](../existence-of-linear-size-well-separated-pair-decompositions.md)
- [Spanners from well-separated pair decompositions](../spanners-from-well-separated-pair-decompositions.md)

## Sources

- S. Arya, G. Das, D. M. Mount, J. S. Salowe and M. Smid, "Euclidean spanners: short, thin, and lanky", *Proceedings of the 27th ACM Symposium on Theory of Computing* (STOC 1995), 489–498, [https://doi.org/10.1145/225058.225191](https://doi.org/10.1145/225058.225191) (Theorems 9 and 11).
