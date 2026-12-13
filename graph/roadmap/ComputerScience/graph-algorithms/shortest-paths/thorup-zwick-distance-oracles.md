# Thorup–Zwick theorem: $O(k n^{1 + 1/k})$-space approximate distance oracles

Every weighted undirected graph admits a compact approximate distance oracle returning $(2k - 1)$-approximate shortest-path distances in $O(k)$ query time using $O(k n^{1 + 1/k})$ space.

**Theorem (Thorup and Zwick, 2001/2005).** Let $G = (V, E, w)$ be an undirected graph on $n$ vertices with $m$ edges and nonnegative real edge weights $w : E \to \mathbb{R}_{\ge 0}$, and let $k \ge 1$ be an integer. There exists a randomized preprocessing algorithm running in expected time $O(k m n^{1/k})$ that constructs a data structure of size

$$
O\!\left(k n^{1 + 1/k}\right)
$$

such that for every query pair $(u, v) \in V \times V$, a deterministic query algorithm returns in $O(k)$ time an estimate $\tilde{d}(u, v)$ satisfying

$$
d_G(u, v) \le \tilde{d}(u, v) \le (2k - 1) \, d_G(u, v).
$$

Assuming the Erdős girth conjecture, every distance oracle with stretch strictly below $2k + 1$ requires $\Omega(n^{1 + 1/k})$ bits of space on some $n$-vertex graphs, so the $O(k n^{1 + 1/k})$ space bound above is optimal up to the factor $k$ and the word size.

## Depends on

- [Weighted Dist](../../../Combinatorics/not-yet-classified/weighted-distance/weighted-dist.md)

## Proof depends on

- [Dijkstra's algorithm with a Fibonacci heap in O(m + n log n) word-RAM time](dijkstra-priority-queue-costs/dijkstra-fibonacci-heap-word-ram.md)

## Expansion

Construct the Thorup–Zwick landmark hierarchy $V = A_0 \supseteq A_1 \supseteq \cdots \supseteq A_{k-1} \supseteq A_k = \emptyset$ by independently subsampling each vertex of $A_i$ into $A_{i+1}$ with probability $n^{-1/k}$. For each vertex $v \in V$, let $p_i(v) \in A_i$ be its nearest landmark in $A_i$ and define its bunch $B(v) = \bigcup_{i=0}^{k-1} \{w \in A_i \setminus A_{i+1} : d_G(v, w) < d_G(v, A_{i+1})\}$. Prove: (1) $\mathbb{E}[|B(v)|] \le k n^{1/k}$ by a geometric-variable bound on the sorted distance list, giving expected total space $O(k n^{1+1/k})$; (2) storing exact distances to $B(v)$ in hash tables lets the $O(k)$-step witness walk $w \leftarrow p_i(u)$ while $w \notin B(v)$ (swapping $u, v$ each step) terminate at a common witness $w \in B(u) \cap B(v)$ with $d_G(w, u) + d_G(w, v) \le (2k - 1)\,d_G(u, v)$ by telescoping triangle inequalities; and (3) modified Dijkstra searches from clusters compute all bunches in expected time $O(k m n^{1/k})$.

## Sources

- M. Thorup and U. Zwick, "Approximate distance oracles", *Journal of the ACM* 52(1) (2005), 1–24 (conference version: *STOC 2001*, 183–192).
