# Thorup–Zwick distance oracles theorem

Every weighted undirected graph admits a compact approximate distance oracle returning $(2k - 1)$-approximate shortest-path distances in $O(k)$ query time using only $O(k n^{1 + 1/k})$ space.

**Theorem (Thorup and Zwick, 2001/2005).** Let $G = (V, E, w)$ be an undirected graph on $n$ vertices with $m$ edges and nonnegative edge weights $w : E \to \mathbb{R}_{\ge 0}$, and let $k \ge 1$ be an integer. There exists a randomized preprocessing algorithm running in expected time $O(k m n^{1/k})$ that constructs a data structure of size

$$
O\!\left(k n^{1 + 1/k}\right)
$$

such that for every query pair $(u, v) \in V \times V$, a deterministic query algorithm returns in $O(k)$ time an estimate $\tilde{d}(u, v)$ satisfying

$$
d_G(u, v) \le \tilde{d}(u, v) \le (2k - 1) \, d_G(u, v).
$$

Assuming the Erdős Girth Conjecture, the $\Omega(n^{1 + 1/k})$ space bound is tight for every stretch strictly smaller than $2k + 1$.

## Depends on

- [Dijkstra's algorithm with a Fibonacci heap in O(m + n log n) word-RAM time](dijkstra-priority-queue-costs/dijkstra-fibonacci-heap-word-ram.md)

## Proof depends on

- [Dijkstra's algorithm with a Fibonacci heap in O(m + n log n) word-RAM time](dijkstra-priority-queue-costs/dijkstra-fibonacci-heap-word-ram.md)

## Expansion

Formalize approximate distance oracles with stretch $\alpha$ and space $S$. Construct the Thorup–Zwick hierarchy of landmark sets $V = A_0 \supseteq A_1 \supseteq \cdots \supseteq A_{k-1} \supseteq A_k = \emptyset$ obtained by sampling each vertex of $A_i$ into $A_{i+1}$ independently with probability $n^{-1/k}$. For each vertex $v$, define its pivot $p_i(v) \in A_i$ minimizing $d_G(v, A_i)$ and its bunch $B(v) = \bigcup_{i=0}^{k-1} \{w \in A_i : d_G(v, w) < d_G(v, A_{i+1})\}$. Prove: (1) $\mathbb{E}[|B(v)|] \le k n^{1/k}$, giving expected total space $O(k n^{1+1/k})$; (2) storing bunches in hash tables answers `dist(u, v)` in $O(k)$ time by iteratively checking $p_i(u) \in B(v)$ and swapping $u, v$; and (3) induction on $i$ via the triangle inequality guarantees stretch at most $2k - 1$.

## Sources

- M. Thorup and U. Zwick, "Approximate distance oracles", *Journal of the ACM* 52(1) (2005), 1–24 (conference version: *STOC 2001*, 183–192).
