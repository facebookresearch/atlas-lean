# Klein's linear-time approximation scheme for planar TSP

Klein gave a linear-time approximation scheme for the traveling salesman problem in planar graphs with arbitrary nonnegative edge weights: for every fixed accuracy, a tour within a factor $1 + \varepsilon$ of optimal is found in time linear in the number of vertices.

**Theorem (Klein, 2008).** Let $G = (V, E)$ be a connected undirected planar graph with $n \ge 2$ vertices and no parallel edges or loops, given by a combinatorial embedding in the plane (so $|E| \le 3n$), with nonnegative real edge weights $w$. A *tour* of $G$ is a closed walk in $G$ that visits every vertex at least once, and $\mathrm{OPT}(G)$ is the minimum total weight of a tour; equivalently, $\mathrm{OPT}(G)$ is the optimal TSP value for the shortest-path metric of $G$ on $V$. There is an absolute constant $c > 1$ such that, for every $\varepsilon \in (0, 1)$, a deterministic algorithm computes a tour of $G$ of weight at most $(1 + \varepsilon)\,\mathrm{OPT}(G)$ in time

$$
O\big(c^{1/\varepsilon^{2}}\, n\big),
$$

counting additions and comparisons of weights at unit cost. If the input may contain parallel edges and loops, with $m$ edges in total, deleting loops and keeping a cheapest edge of each parallel class takes $O(m)$ time and does not change $\mathrm{OPT}$, giving total time $O(m + c^{1/\varepsilon^{2}} n)$; some such reading of the input is necessary, since an unread parallel edge may have weight $0$.

## Expansion

The algorithm (with $\varepsilon$ replaced by $\varepsilon/2$) has four steps. *Spanner step:* in linear time, find a subgraph $H$ of $G$ with $w(H) \le \rho\, \mathrm{OPT}(G)$ for $\rho = 1 + 2/\varepsilon$ and $\mathrm{OPT}(H) \le (1 + \varepsilon)\,\mathrm{OPT}(G)$, starting from a minimum spanning tree and adding edges so that every face boundary is cheap relative to the tree. *Slicing step:* do a breadth-first search in the planar dual of $H$ from the infinite face; an edge whose dual endpoints have levels $\ell$ and $\ell + 1$ gets level $\ell$; choose $t \in \{0, \dots, k-1\}$ minimizing the weight of the class $S$ of edges whose level is congruent to $t$ modulo $k$, so $w(S) \le w(H)/k$, and define slice $i$ as the subgraph of edges with an endpoint at a dual level in $(t + (i-1)k, t + ik]$. Slices overlap only in edges of $S$, and each connected component of the dual of each slice has a spanning tree of depth at most $k + 1$, hence branchwidth at most $2k + 3$.

*Dynamic programming step:* in each connected component of each slice, compute a minimum-weight Eulerian connected multi-subgraph by dynamic programming over a branch decomposition, in time $O(c_0^{k} n')$ for a component of size $n'$, using the embedding (a rotation system) to keep the number of states single-exponential in $k$. *Combining step:* take the **multiset sum** (disjoint union with multiplicities) of the multi-subgraphs found for all components of all slices. Every vertex has even degree in each of them, hence in the multiset sum; an ordinary union of two overlapping Eulerian subgraphs need not be even, which is why multiplicities are kept. The sum is connected and spans $V$: every edge of $H$ lies in some slice and hence in some slice component, each found multi-subgraph is connected and visits every vertex of its component, and, $H$ being connected, consecutive edges of any path of $H$ lie in components that share their common vertex. An Euler circuit of the sum is therefore a tour of $H$, hence of $G$. Its weight is $\sum_i \mathrm{OPT}(\text{slice } i)$, summed over slice components, which is bounded by charging a fixed optimal tour $M$ of $H$, taken as a multiset of edges; by Klein's Lemma 6 one may assume that $M$ uses each edge at most twice. For each slice $i$ let $M_i$ be the submultiset of edges of $M$ lying in slice $i$. The slice construction (the source's proof of Theorem 4) adds a multiset $D_i$ of edges of the level-$S$ cycles bounding slice $i$ so that $M_i + D_i$ has even degrees and has, for each component of slice $i$, a connected part visiting all of its vertices, with $\sum_i w(D_i) \le 2\,w(S)$. Two distinct sources of overlap cost must be counted separately. The repair edges cost $\sum_i w(D_i) \le 2w(S)$. In addition, an edge of $M$ lying in $S$ belongs to two adjacent slices, so it is inherited by both $M_i$ and $M_{i+1}$; hence $\sum_i w(M_i) = w(M) + w(M \cap S) \le \mathrm{OPT}(H) + 2\,w(S)$, where $M \cap S$ is counted with multiplicity and the last step uses that $M$ uses each edge at most twice. Altogether $\sum_i \mathrm{OPT}(\text{slice } i) \le \sum_i w(M_i + D_i) \le \mathrm{OPT}(H) + 4\,w(S) \le (1 + \varepsilon)\,\mathrm{OPT}(G) + 4\rho\, \mathrm{OPT}(G)/k$. Taking $k = \lceil 4\rho/\varepsilon \rceil = O(1/\varepsilon^{2})$ gives weight at most $(1 + 2\varepsilon)\,\mathrm{OPT}(G)$ and the stated running time, since the running time depends on $k$ only through the factor $c_0^{k}$. (The source's Theorem 4 states the sharper bound $\mathrm{OPT}(H) + 2w(S)$; the looser bound charged explicitly here suffices, at the cost of doubling $k$.) A preliminary version used thinning of the dual (contracting the class $S$ in the primal) instead of overlapping slices; the slicing argument above is the one in the cited journal version.

Key unstated prerequisites needed before this node is ready for formalization:

- Plane embeddings given by rotation systems, the planar dual, and the edge bound $|E| \le 3n$ for simple planar graphs.
- The spanner lemma with constants $\rho = 1 + 2/\varepsilon$ and $1 + \varepsilon$.
- Dual breadth-first levels, the slice construction, the overlap bound $w(S) \le w(H)/k$, the per-slice parity and connectivity repair $D_i$ with $\sum_i w(D_i) \le 2w(S)$, the charge $\sum_i w(M_i) \le \mathrm{OPT}(H) + 2w(S)$ for optimum edges inherited by two adjacent slices, and the depth bound for duals of slice components.
- Lemma 6 of the source: some minimum-weight tour uses every edge at most twice.
- The branchwidth bound $2k + 3$ for planar graphs whose dual has a spanning tree of depth $k + 1$, and dynamic programming for minimum Eulerian connected multi-subgraphs over branch decompositions.
- Euler circuits in connected even multigraphs, turning the multiset sum of the slice multi-subgraphs into a tour.

## Depends on

- [Planarity by forbidden minors](../../../GraphTheory/graph-coloring/part-01/four-color-theorem/is-planar.md)

## Proof depends on

- [Planarity by forbidden minors](../../../GraphTheory/graph-coloring/part-01/four-color-theorem/is-planar.md)
- [Edge and face bounds for planar graphs](../../../GraphTheory/planar-graphs-and-minors/edge-and-face-bounds-for-planar-graphs.md)
- [Rotation system](../../../GraphTheory/planar-graphs-and-minors/planar-graphs-of-positive-combinatorial-curvatur/is-rotation-system.md)
- [Branch decompositions of width at most K](../../../TheoryOfComputation/np-completeness/graph-coloring-and-partitioning/branchwidth/branchwidth-is-branch-decomposition-of-width.md)
- [Euler circuits in edge-indexed multigraphs whose non-isolated vertices are connected](../../../GraphTheory/paths-cycles-connectivity/eulerian-circuits/exists-indexed-eulerian-connected-suppor.md)

## Sources

- P. N. Klein, "A linear-time approximation scheme for TSP in undirected planar graphs with edge-weights", SIAM Journal on Computing 37(6) (2008), 1926–1952, [https://doi.org/10.1137/060649562](https://doi.org/10.1137/060649562) (Theorem 1 in Section 1, for graphs without parallel edges; the four-step approach in Section 1.2 and the spanner properties in Section 1.3; slices, the overlap bound, the repair sets $D_i$ in the proof of Theorem 4, and Theorem 5 in Section 4; Lemma 6 on tours using each edge at most twice; the algorithm, running time and correctness in Section 5; the dynamic program in Section 6 and the branchwidth bound in Section 7).
