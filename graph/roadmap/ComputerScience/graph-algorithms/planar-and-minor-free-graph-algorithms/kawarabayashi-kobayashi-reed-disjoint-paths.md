# Kawarabayashi–Kobayashi–Reed quadratic-time disjoint paths

Kawarabayashi, Kobayashi and Reed improved the Robertson–Seymour algorithm for the $k$ disjoint paths problem and for minor testing from cubic to quadratic time for every fixed $k$ and every fixed minor.

**Theorem (Kawarabayashi, Kobayashi and Reed, 2012).** For every integer $k \ge 1$ there is an algorithm that, given a finite graph $G$ with $n$ vertices and vertices $s_1, t_1, \dots, s_k, t_k$, decides in $O(n^{2})$ time whether there are pairwise vertex-disjoint paths joining $s_i$ to $t_i$ for $1 \le i \le k$, and finds them if they exist. For every finite graph $H$ there is an algorithm that decides in $O(n^{2})$ time whether $H$ is a minor of a given graph with $n$ vertices. The constants hidden in $O(\cdot)$ depend on $k$, respectively on $H$.

## Expansion

The algorithm follows the Robertson–Seymour irrelevant-vertex strategy: while the treewidth is large, find a vertex whose deletion does not change the answer and delete it; once the treewidth is bounded, solve the problem by dynamic programming on a tree decomposition. The improvement from cubic to quadratic time comes from making each of the $O(n)$ rounds run in linear time. First the instance is reduced to a graph with $O(n)$ edges: a graph with more than $c_k n$ edges contains a large clique minor, which either routes the paths or allows a reduction. Then, in each round, a linear-time treewidth approximation either certifies small treewidth or exhibits a large wall, in which an irrelevant vertex is found in linear time, replacing the more expensive steps of the original algorithm.

The formal plan builds on the Robertson–Seymour structure results (flat walls, irrelevant vertices) and adds the sparsification lemma and the faster round analysis.

Key unstated prerequisites needed before this node is ready for formalization:

- The Robertson–Seymour irrelevant vertex theorem for the disjoint paths problem.
- Graphs with more than $c_k n$ edges contain a $K_{2k}$ minor, used to route or sparsify.
- Linear-time constant-factor approximation of treewidth for fixed width bounds.
- The cubic-time Robertson–Seymour algorithm, whose framework is refined here.

## Depends on

- [Graph minor relation](../../../GraphTheory/planar-graphs-and-minors/graph-minors/is-minor.md)

## Proof depends on

- [Graph minor relation](../../../GraphTheory/planar-graphs-and-minors/graph-minors/is-minor.md)
- [Grid theorem (Robertson–Seymour)](../../../GraphTheory/planar-graphs-and-minors/tree-width/exists-grid-minor-of-not-has-treewidth-a.md)

## Sources

- K. Kawarabayashi, Y. Kobayashi and B. Reed, "The disjoint paths problem in quadratic time", Journal of Combinatorial Theory, Series B 102(2) (2012), 424–435, [https://doi.org/10.1016/j.jctb.2011.07.004](https://doi.org/10.1016/j.jctb.2011.07.004) (main theorem, as stated in the abstract).
