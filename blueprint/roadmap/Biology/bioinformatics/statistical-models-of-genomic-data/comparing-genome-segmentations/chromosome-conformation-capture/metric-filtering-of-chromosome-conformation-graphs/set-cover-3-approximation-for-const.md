# Set-cover 3-approximation for ConsT

This page treats ConsT, the most lenient form of metric filtering of a chromosome conformation graph, in which only triangles must obey the triangle inequality. It asks how ConsT relates to minimum-weight set cover, and how close a polynomial-time algorithm can come to the best filtering.

Let $G = (V,E)$ be a graph with vertex set $V$ and edge set $E$, whose edges carry a nonnegative length $d(e)$ (an inferred spatial distance) and a positive reward $r(e)$ (a confidence). **ConsT** asks for $S \subseteq E$ maximizing $R(S) = \sum_{e\in S} r(e)$ such that every $e \in S$ is consistent: for every path $P$ of at most $2$ edges of $S$ joining the endpoints of $e$, $\sum_{e'\in P} d(e') \ge d(e)$. So only triangles must satisfy the triangle inequality. A graph is consistent when all of its edges are consistent. A triangle of $G$ violates the triangle inequality when the length of one of its edges is larger than the sum of the lengths of its other two edges.

Let $\bar\Delta$ be the set of triangles of $G$ violating the triangle inequality, and for each edge $\{u,v\}$ let $S_{uv} \subseteq \bar\Delta$ be the violated triangles containing it, with cost $r(\{u,v\})$. The sets corresponding to a set of removed edges are the sets $S_{uv}$ of those edges. Minimum-weight set cover on $\{S_{uv}\}$ asks for a collection of these sets whose union is $\bar\Delta$ and whose total cost is as small as possible. The removed reward of a set of removed edges is the sum of their rewards. The optimal removed reward is the smallest removed reward of an edge set whose removal leaves a consistent graph. An LP-rounding algorithm solves the linear-programming relaxation of this set cover and rounds its solution to a cover.

**Theorem.** Removing a set of edges leaves a consistent graph iff the corresponding sets cover $\bar\Delta$, so ConsT is equivalent to minimum-weight set cover on $\{S_{uv}\}$ (maximizing the kept reward = minimizing the removed reward). Since every violated triangle lies in exactly three sets, an LP-rounding algorithm removes at most $3$ times the optimal removed reward.

## Depends on

None.

## Proof depends on

None.

## Sources

- G. Duggal, R. Patro, E. Sefer, H. Wang, D. Filippova, S. Khuller, C. Kingsford, "Resolving spatial inconsistencies in chromosome conformation measurements", Algorithms for Molecular Biology 8:8 (2013), Algorithms, section "A set-cover-based algorithm", <https://doi.org/10.1186/1748-7188-8-8>, PMCID PMC3655033.
