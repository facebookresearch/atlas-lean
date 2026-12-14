# Duan–Mao–Mao–Shu–Yin: breaking the sorting barrier for directed SSSP

Duan, Mao, Mao, Shu and Yin gave a deterministic algorithm for single-source shortest paths in directed graphs with nonnegative real weights running in $O(m \log^{2/3} n)$ time in the comparison–addition model, which is below Dijkstra's $O(m + n \log n)$ bound on sparse graphs.

**Theorem (Duan, Mao, Mao, Shu and Yin, 2025).** In the comparison–addition model, where edge weights are real numbers accessed only by comparisons and additions, each of unit cost, there is a deterministic algorithm that, given a directed graph $G = (V, E)$ with $n = |V| \ge 2$ vertices and $m = |E|$ edges given by adjacency lists, nonnegative real edge weights $w \colon E \to \mathbb{R}_{\ge 0}$ and a source $s \in V$, computes the distance $d(s, v) \in \mathbb{R}_{\ge 0} \cup \{\infty\}$ for every $v \in V$, together with a shortest-path tree of the vertices reachable from $s$, in

$$
O\big(n + m \log^{2/3} n\big)
$$

time. Under the source's standing promise that every vertex is reachable from $s$ (so $m \ge n - 1$), the bound is $O(m \log^{2/3} n)$; in general, a preliminary search in $O(n + m)$ time marks the unreachable vertices, sets their distance to $\infty$, and restricts the main algorithm to the reachable part.

## Expansion

The algorithm is a recursive divide-and-conquer on distance ranges that mixes Dijkstra's algorithm with Bellman–Ford relaxation. A procedure *BMSSP* (bounded multi-source shortest path) takes a distance bound $B$ and a set $S$ of frontier vertices and settles all vertices whose distance is below $B$ and whose shortest path passes through $S$. Its postcondition: it returns a bound $B' \le B$ and the set $U$ of vertices with distance below $B'$ whose shortest paths pass through $S$, all with exact distances, and either $B' = B$ (successful execution) or $|U|$ reaches the workload limit of the current level. To avoid sorting the whole frontier, it first runs $k = \lfloor \log^{1/3} n \rfloor$ rounds of Bellman–Ford relaxation from $S$, producing an explored set $W$; either $|W|$ exceeds $k|S|$, in which case $S$ itself serves as the pivot set, or it identifies a set of *pivots* $P \subseteq S$, the roots of the relaxation forest whose trees contain at least $k$ vertices, with $|P| \le |W|/k$ (Lemma 3.2 of the source). The recursion then works only with pivots, using a partial-sorting data structure that supports batch insertions and extraction of the smallest $M$ keys. Choosing $k$ and the branching factor $t = \lfloor \log^{2/3} n \rfloor$ balances the recursion depth $\log n / t$ against the per-level cost.

A faithful formalization needs the reduction to constant-degree graphs, the pivot-finding lemma, the specification and amortized analysis of the partial-sorting structure, and the correctness and cost of BMSSP by induction on recursion level.

Key unstated prerequisites needed before this node is ready for formalization:

- Reduction of single-source shortest paths on arbitrary directed graphs to graphs of maximum in- and out-degree at most $2$, with $O(m)$ vertices and edges, preserving distances.
- Correctness of label-correcting relaxation: after $k$ rounds of Bellman–Ford relaxation, every vertex whose shortest path from the frontier has at most $k$ edges carries its exact distance.
- A batched priority structure supporting insert, batch-prepend and pull of the $M$ smallest keys within the stated amortized bounds.
- The invariants and cost recurrence of the bounded multi-source procedure, solved for the chosen parameters $k$ and $t$.

## Depends on

None.

## Proof depends on

- [Dijkstra's algorithm with a Fibonacci heap in O(m + n log n) word-RAM time](dijkstra-fibonacci-heap-word-ram.md)
- [Bellman-Ford distances are realized by walks](../bellman-ford-algorithm/bellman-ford-distance-realized.md)

## Sources

- R. Duan, J. Mao, X. Mao, X. Shu and L. Yin, "Breaking the sorting barrier for directed single-source shortest paths", Proceedings of the 57th Annual ACM Symposium on Theory of Computing (STOC 2025), 36–44, [https://doi.org/10.1145/3717823.3718179](https://doi.org/10.1145/3717823.3718179) (main theorem, stated in Section 1 under the reachability promise of Section 2; the pivot lemma (Lemma 3.2) and the bounded multi-source procedure in Section 3).
