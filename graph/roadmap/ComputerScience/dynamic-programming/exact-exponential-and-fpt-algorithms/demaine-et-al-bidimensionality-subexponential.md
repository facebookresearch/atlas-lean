# Demaine–Fomin–Hajiaghayi–Thilikos subexponential FPT on H-minor-free graphs

Demaine, Fomin, Hajiaghayi and Thilikos gave $2^{O(\sqrt{k})} n^{O(1)}$ algorithms for vertex cover and dominating set on every class of graphs excluding a fixed minor, and a framework of bidimensional problems with such algorithms on bounded-genus graphs.

**Theorem (Demaine, Fomin, Hajiaghayi and Thilikos, 2005).** Fix a finite graph $H$. A finite simple graph $G$ is *$H$-minor-free* if $H$ is not a minor of $G$. There are constants $c_H, h_H$ depending only on $H$ and deterministic algorithms that, given an $H$-minor-free graph $G$ with $n$ vertices and an integer $k \ge 0$, decide in time

$$
2^{c_H \sqrt{k}}\, n^{h_H}
$$

whether $G$ has a vertex cover of at most $k$ vertices, and whether $G$ has a dominating set of at most $k$ vertices. In particular the running time is polynomial in $n$ when $k = O(\log^{2} n)$. The classes covered include planar graphs, graphs of bounded genus, single-crossing-minor-free graphs, and every proper minor-closed class of graphs.

## Expansion

The method combines a combinatorial bound with dynamic programming. On the combinatorial side, the problems are *bidimensional*: on the $(r \times r)$-grid any vertex cover has size $\Omega(r^{2})$, and vertex cover does not increase under taking minors; dominating set does not increase under edge contraction (but can increase under edge deletion), and every partially triangulated $(r \times r)$-grid has dominating sets only of size $\Omega(r^{2})$, so for dominating set the argument uses contractions to partially triangulated grids rather than ordinary minors. For graphs of Euler genus $g \ge 0$ the authors show that excluding the $(r \times r)$-grid as a minor (respectively as a contraction to a partially triangulated grid, for the contraction-closed problems) bounds the treewidth by $O((g + 1)\, r)$; for planar graphs this is the bound $O(r)$ of Robertson, Seymour and Thomas. Hence a yes-instance has treewidth $O((g+1)\sqrt{k})$; a tree decomposition of that width is found (or the answer is "no"), and dynamic programming over it runs in $2^{O(\sqrt{k})} n^{O(1)}$ time for fixed $g$. For general $H$-minor-free graphs they use the Robertson–Seymour structure theorem, which decomposes $G$ by clique-sums into pieces that are almost embeddable in surfaces of bounded genus; the bounded-genus bounds are applied to the pieces, and the dynamic programming is carried out over the clique-sum decomposition, giving the exponent $h_H$.

Key unstated prerequisites needed before this node is ready for formalization:

- Grid bounds for bounded genus: a graph of Euler genus $g$ with no $(r \times r)$-grid minor has treewidth $O((g + 1)\, r)$, and the contraction analogue for partially triangulated grids, with the constants of the source.
- Bidimensionality lower bounds: vertex cover of the $(r \times r)$-grid and dominating set of partially triangulated $(r \times r)$-grids have size $\Omega(r^{2})$; minor-closedness of vertex cover and contraction-closedness of dominating set.
- Dynamic programming over a tree decomposition of width $w$ solving vertex cover and dominating set in $2^{O(w)} n$ time.
- Robertson–Seymour structure theorem for $H$-minor-free graphs and the algorithm computing such a decomposition.

## Depends on

- [Graph minor relation](../../../GraphTheory/planar-graphs-and-minors/graph-minors/is-minor.md)

## Proof depends on

- [Graph minor relation](../../../GraphTheory/planar-graphs-and-minors/graph-minors/is-minor.md)
- [Grid theorem (Robertson–Seymour)](../../../GraphTheory/planar-graphs-and-minors/tree-width/exists-grid-minor-of-not-has-treewidth-a.md)
- [Tree-decomposition](../../../GraphTheory/planar-graphs-and-minors/tree-width/tree-decomposition.md)

## Sources

- E. D. Demaine, F. V. Fomin, M. Hajiaghayi and D. M. Thilikos, "Subexponential parameterized algorithms on bounded-genus graphs and $H$-minor-free graphs", Journal of the ACM 52(6) (2005), 866–893, [https://doi.org/10.1145/1101821.1101823](https://doi.org/10.1145/1101821.1101823) (main theorems for vertex cover and dominating set on $H$-minor-free graphs, stated in Section 1; the bounded-genus grid–treewidth bounds and bidimensionality arguments in the following sections).
