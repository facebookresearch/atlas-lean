# Althöfer–Das–Dobkin–Joseph–Soares graph spanner theorem

Every weighted undirected graph contains a sparse $(2k - 1)$-spanner with at most $O(n^{1 + 1/k})$ edges and bounded total weight, constructed by a simple Kruskal-style greedy algorithm.

**Theorem (Althöfer, Das, Dobkin, Joseph, and Soares, 1993).** Let $G = (V, E, w)$ be a connected undirected graph on $n$ vertices with nonnegative edge weights $w : E \to \mathbb{R}_{\ge 0}$, and let $k \ge 1$ be an integer. Consider the greedy spanner $H \subseteq G$ obtained by sorting the edges of $G$ in non-decreasing order of weight and inserting each edge $e = (u, v)$ into $H$ if and only if $d_H(u, v) > (2k - 1) w(e)$. Then:

1. (**Stretch**) For all $u, v \in V$, $d_G(u, v) \le d_H(u, v) \le (2k - 1) \, d_G(u, v)$.
2. (**Sparsity**) The girth of $H$ exceeds $2k$, and consequently $|E(H)| \le n \lceil n^{1/k} \rceil$ (in fact $O(n^{1 + 1/k})$ edges).
3. (**Lightness**) The total weight of $H$ satisfies $w(H) \le (1 + n / (2k)) \, w(\mathrm{MST}(G))$.

Assuming the Erdős Girth Conjecture, the $n^{1 + 1/k}$ edge bound is asymptotically optimal for $(2k - 1)$-spanners.

## Depends on

- [Dijkstra's algorithm with a Fibonacci heap in O(m + n log n) word-RAM time](dijkstra-priority-queue-costs/dijkstra-fibonacci-heap-word-ram.md)

## Proof depends on

- [Dijkstra's algorithm with a Fibonacci heap in O(m + n log n) word-RAM time](dijkstra-priority-queue-costs/dijkstra-fibonacci-heap-word-ram.md)

## Expansion

Formalize multiplicative $t$-spanners of weighted undirected graphs and the greedy spanner algorithm. Prove: (1) every rejected edge $(u, v)$ already has a $u$–$v$ path in $H$ of length at most $(2k - 1) w(u, v)$, so by induction along shortest paths $d_H(x, y) \le (2k - 1) d_G(x, y)$ for all $x, y$; (2) $H$ contains no simple cycle of length $\le 2k$ (when the heaviest edge $(u, v)$ of a cycle of length $\le 2k$ was considered, the remaining $\le 2k - 1$ edges of the cycle already formed a path of length $\le (2k - 1) w(u, v)$, so $(u, v)$ would not be added); and (3) apply the Bondy–Simonovits / Moore bound for graphs of girth $\ge 2k + 1$ to prove $|E(H)| = O(n^{1 + 1/k})$.

## Sources

- I. Althöfer, G. Das, D. Dobkin, D. Joseph, and J. Soares, "On sparse spanners of weighted graphs", *Discrete & Computational Geometry* 9(1) (1993), 81–100.
