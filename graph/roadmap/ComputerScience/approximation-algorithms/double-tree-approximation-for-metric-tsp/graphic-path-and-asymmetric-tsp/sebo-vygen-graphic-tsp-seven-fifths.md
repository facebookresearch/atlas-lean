# Sebő–Vygen 7/5-approximation for graphic TSP

Sebő and Vygen optimize ear decompositions using forest representations of hypergraphs to obtain a 7/5-approximation for the TSP on graph metrics, 3/2 for its path version, and 4/3 for the smallest 2-edge-connected spanning subgraph, each proved against an LP lower bound.

**Theorem (Sebő and Vygen, 2014).** Let $G = (V, E)$ be a finite connected simple undirected graph with $n = |V| \ge 3$ vertices. A *tour* of $G$ is a closed walk in $G$ that visits every vertex at least once; its length is its number of edge traversals, and $\mathrm{OPT}(G)$ denotes the minimum length of a tour. Equivalently, $\mathrm{OPT}(G)$ is the optimum of the metric TSP on $V$ with the shortest-path distance $d_G$ of $G$. There are deterministic polynomial-time algorithms with the following guarantees.

(i) *Graph-TSP.* Given such a $G$, the algorithm outputs a tour of length at most $\tfrac{7}{5}\,\mathrm{OPT}(G)$.

(ii) *Graph $s$–$t$ path TSP.* Given such a $G$ and vertices $s, t \in V$, the algorithm outputs a walk from $s$ to $t$ visiting every vertex, of length at most $\tfrac{3}{2}$ times the minimum length of such a walk. (This is the special case of the source's $3/2$-approximation for the connected-$T$-join problem.)

(iii) *Two-edge-connected spanning subgraph.* If $G$ is moreover $2$-edge-connected, the algorithm outputs a $2$-edge-connected spanning subgraph of $G$ with at most $\tfrac{4}{3}$ times the minimum number of edges of such a subgraph.

Each guarantee is proved against a lower bound given by a linear programming relaxation; in (i) this is the subtour elimination (Held–Karp) LP of $(V, d_G)$, so its integrality ratio on graph metrics is at most $7/5$.

## Expansion

An *ear decomposition* of a $2$-edge-connected graph builds it from a cycle by adding paths or cycles (ears) whose endpoints lie on what is already built; ears of length one are trivial and short even ears are the expensive ones. The authors start from an ear decomposition maximizing the number of odd ears (computable in polynomial time by Frank's theorem, whose min-max formula bounds the number of even ears by an LP quantity) and turn it into a *nice* ear decomposition, in which short ears are pendant and pairwise vertex-disjoint, using forest representations of hypergraphs. Deleting the trivial ears, and where profitable further edges of the short ears, leaves a connected spanning subgraph; adding a minimum $T$-join that corrects parities gives an Eulerian multigraph, hence a tour. A careful accounting of how many edges each kind of ear contributes, compared with the LP bound $\mathrm{OPT}_{\mathrm{LP}} \ge n$ and the Frank-type bound on even ears, yields $7/5$. The path version uses the same decomposition with the parity set adjusted by $\{s,t\}$, and the $2$-edge-connected subgraph result keeps all nontrivial ears and removes trivial ones.

A formalization needs Frank's ear decomposition min-max theorem, the nice-ear lemma, the $T$-join parity correction and the LP lower bounds used in the counting.

Key unstated prerequisites needed before this node is ready for formalization:

- Ear decompositions of $2$-edge-connected graphs, and Frank's theorem computing an ear decomposition with the minimum number of even ears, with its LP-based min-max formula.
- The nice-ear-decomposition lemma: short ears can be made pendant and pairwise vertex-disjoint without increasing the number of even ears.
- Euler's theorem and $T$-joins: a connected multigraph plus a $T$-join on its odd-degree vertices has a closed walk through every edge.
- Lower bounds: every tour and every $2$-edge-connected spanning subgraph uses at least $n$ edges, and the subtour LP value of $(V, d_G)$ is at most $\mathrm{OPT}(G)$.

## Depends on

- [Subtour elimination LP of a metric TSP instance](../../metric-k-center-steiner-tree-and-tsp/max-entropy-metric-tsp/subtour-elimination-lp.md)

## Proof depends on

- [Subtour elimination LP of a metric TSP instance](../../metric-k-center-steiner-tree-and-tsp/max-entropy-metric-tsp/subtour-elimination-lp.md)

## Sources

- A. Sebő and J. Vygen, "Shorter tours by nicer ears: 7/5-approximation for the graph-TSP, 3/2 for the path version, and 4/3 for two-edge-connected subgraphs", Combinatorica 34(5) (2014), 597–629, [https://doi.org/10.1007/s00493-014-2960-3](https://doi.org/10.1007/s00493-014-2960-3) (main results as stated in the abstract: ratios 7/5, 3/2 for connected $T$-joins including the $s$-$t$ path version, and 4/3, deduced from LP lower bounds).
