# Ford–Fulkerson integrality and Dinic complexity bounds

Augmenting-path maximum flow preserves integrality for integral capacities and terminates in $O(|V||E|^2)$ time under shortest-path augmentations (Edmonds–Karp) and $O(|V|^2|E|)$ time under blocking flows (Dinic), sharpening to $O(|E|\min(|V|^{2/3}, |E|^{1/2}))$ on unit-capacity networks, whereas arbitrary augmenting paths can fail to converge on irrational capacities.

Let $N = (V, A, c, s, t)$ be a finite capacitated directed network with $n = |V| \ge 2$, $m = |A| \ge 1$, $s \ne t$, and nonnegative arc capacities $c : A \to \mathbb{R}_{\ge 0}$.

1. (**Ford–Fulkerson integrality and irrational counterexample**) If $c(a) \in \mathbb{Z}_{\ge 0}$ for all $a \in A$ and a maximum flow has finite value $F^*$, then the Ford–Fulkerson augmenting-path method terminates in at most $F^*$ augmentations with an integral maximum flow. By contrast, when irrational capacities are permitted (for example Ford and Fulkerson's 10-vertex network or Zwick's 6-vertex, 8-arc network with golden-ratio capacities $\phi = (\sqrt{5} - 1)/2$), an infinite sequence of valid augmenting paths can converge to a flow value strictly smaller than the maximum flow value.
2. (**Edmonds–Karp complexity**) Choosing a shortest (fewest-arc) residual $s$–$t$ path at each step performs at most $n m / 2$ augmentations and runs in $O(n m^2)$ time, independently of the capacity magnitudes (even for real capacities).
3. (**Dinic complexity**) Computing a blocking flow per level-graph phase takes $O(n m)$ time per phase over at most $n - 1$ phases, giving total time $O(n^2 m)$. On a **simple** directed network (no parallel arcs) with unit capacities ($c \equiv 1$), Dinic's algorithm runs in $O(m \min(n^{2/3}, m^{1/2}))$ time (and $O(m \sqrt{n})$ for simple unit-capacity networks where every vertex other than $s, t$ has in-degree or out-degree at most $1$, as in bipartite matching).

## Proof idea

For (1), each integral bottleneck capacity is at least $1$, so the flow value increases by at least $1$ per augmentation while remaining integral; the irrational counterexample uses $\phi^k = \phi^{k-2} - \phi^{k-1}$ to cycle through augmenting paths of geometric capacities summing to a finite limit strictly below the min-cut. For (2), every arc becomes critical at most $n/2$ times because shortest-path distances from $s$ never decrease and strictly increase by at least $2$ between consecutive saturations of an arc. For (3), the Dinitz phase lemma bounds the number of phases by $n - 1$, and each phase advances dead-end pointers across $O(m)$ arcs and saturates at most $m$ paths of length $\le n$. On unit-capacity networks, after $k$ phases the residual distance from $s$ to $t$ exceeds $k$, forcing either a small cut of at most $m/k$ edges (so at most $m/k$ further flow units remain; balancing $k = \sqrt{m}$ gives $O(m^{3/2})$) or two adjacent levels each of size at most $n/k$ with at most $(n/k)^2$ edges between them (balancing $k = n^{2/3}$ gives $O(m n^{2/3})$).

## Depends on

- [Max-flow min-cut theorem](../max-flow-min-cut-theorem/max-flow-min-cut.md)
- [Edmonds-Karp computes a maximum flow and a minimum cut](../../../ComputerScience/graph-algorithms/spanning-trees-flows-matchings/edmonds-karp-algorithm/edmonds-karp-max-flow-min-cut.md)
- [Correctness of Dinitz's algorithm](../../../ComputerScience/graph-algorithms/spanning-trees-flows-matchings/blocking-flows-and-push-relabel/dinitz-algorithm-correctness.md)

## Proof depends on

- [Edmonds-Karp computes a maximum flow and a minimum cut](../../../ComputerScience/graph-algorithms/spanning-trees-flows-matchings/edmonds-karp-algorithm/edmonds-karp-max-flow-min-cut.md)
- [Correctness of Dinitz's algorithm](../../../ComputerScience/graph-algorithms/spanning-trees-flows-matchings/blocking-flows-and-push-relabel/dinitz-algorithm-correctness.md)
- [Dinitz phase lemma](../../../ComputerScience/graph-algorithms/spanning-trees-flows-matchings/blocking-flows-and-push-relabel/dinitz-phase-lemma.md)

## Sources

- L. R. Ford Jr. and D. R. Fulkerson, *Flows in Networks*, Princeton University Press, 1962, Ch. I, §5–8, <https://doi.org/10.1515/9781400875184>
- J. Edmonds and R. M. Karp, "Theoretical improvements in algorithmic efficiency for network flow problems", *Journal of the ACM* 19(2) (1972), 248–264, Theorem 1, <https://doi.org/10.1145/321694.321699>
- E. A. Dinic, "Algorithm for solution of a problem of maximum flow in a network with power estimation", *Soviet Mathematics Doklady* 11 (1970), 1277–1280.
- U. Zwick, "The smallest networks on which the Ford–Fulkerson maximum flow procedure may fail to terminate", *Theoretical Computer Science* 148(1) (1995), 165–170, <https://doi.org/10.1016/0304-3975(95)00022-O>
- S. Even and R. E. Tarjan, "Network flow and testing graph connectivity", *SIAM Journal on Computing* 4(4) (1975), 507–518, Theorems 1–2, <https://doi.org/10.1137/0204043>
