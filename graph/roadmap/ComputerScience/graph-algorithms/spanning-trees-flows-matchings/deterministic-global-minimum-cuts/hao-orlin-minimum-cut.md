# Hao–Orlin minimum cut in one maximum-flow time

Hao and Orlin showed that a minimum cut of a directed graph with nonnegative capacities, minimized over all vertex bipartitions, can be found in the time of a single push–relabel maximum flow computation, $O(nm \log(n^2/m))$.

**Theorem (Hao and Orlin, 1994).** Let $G = (V, A)$ be a directed graph with $n = |V| \ge 2$ vertices and nonnegative real capacities $u$ on its arcs, given by adjacency lists. For $\emptyset \ne S \subsetneq V$ let $u(\delta^{+}(S))$ be the total capacity of arcs leaving $S$. There is a deterministic algorithm that computes a set $S^{\ast}$ with

$$
u(\delta^{+}(S^{\ast})) = \min_{\emptyset \ne S \subsetneq V} u(\delta^{+}(S)),
$$

counting arithmetic operations and comparisons on capacities, as follows. Parallel arcs are first merged by adding their capacities and loops are deleted, in time linear in the input; let $m$ be the number of arcs of the resulting simple digraph, so $m \le n(n-1)$. If this digraph is not strongly connected, a set $S$ with $u(\delta^{+}(S)) = 0$ is found by a search in $O(n + m)$ time. Otherwise $m \ge n$, so $n^{2}/m \ge n/(n-1) > 1$, and the algorithm runs in $O(nm \log(n^{2}/m))$ time. The same bounds hold for undirected graphs by replacing each edge with two opposite arcs.

## Expansion

Fix a vertex $s$. A minimum cut either has $s$ on its source side or on its sink side; the second case is the first case in the reversed graph, so it suffices to compute $\min \{u(\delta^{+}(S)) : s \in S \ne V\}$. Naively this needs $n - 1$ maximum-flow computations, one per choice of sink. Hao and Orlin run a single push–relabel computation in which sinks are chosen in a sequence: after the current sink $t$ is processed, it is merged into the source side and a new sink is chosen among the vertices of minimum distance label. Distance labels are maintained relative to the changing sinks with a *dormant* set mechanism, and the total number of relabels, saturating pushes and nonsaturating pushes is bounded as for one maximum flow; with dynamic trees this gives $O(nm \log(n^2/m))$.

The formal plan requires the push–relabel invariants, their preservation under sink changes and dormant sets, and the global operation counts.

Key unstated prerequisites needed before this node is ready for formalization:

- Push–relabel (preflow–push) maximum flow, its valid-labeling invariant and the bounds on relabels and saturating pushes.
- Dynamic trees (link-cut trees) with logarithmic amortized operations, used to batch nonsaturating pushes.
- The max-flow min-cut theorem identifying a minimum $s$-$t$ cut from a maximum preflow.
- The sink-sequencing lemma: merging a processed sink into the source side preserves validity of the labels for the remaining vertices.

## Depends on

None.

## Proof depends on

- [Edmonds-Karp computes a maximum flow and a minimum cut](../edmonds-karp-algorithm/edmonds-karp-max-flow-min-cut.md)
- [Relabel-to-front maximum flow in O(|V|^3) word-RAM time](../blocking-flows-and-push-relabel/relabel-to-front-word-ram.md)
- [Link-cut trees take logarithmic amortized time](../../../data-structures/disjoint-sets-and-dynamic-trees/link-cut-tree/link-cut-trees-take-logarithmic-amortized-time.md)

## Sources

- J. Hao and J. B. Orlin, "A faster algorithm for finding the minimum cut in a directed graph", Journal of Algorithms 17(3) (1994), 424–446, [https://doi.org/10.1006/jagm.1994.1043](https://doi.org/10.1006/jagm.1994.1043) (main theorem, the $O(nm \log(n^{2}/m))$ bound for simple directed networks, stated in Section 1; the sink-sequencing push–relabel algorithm in the body).
