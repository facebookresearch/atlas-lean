# Zwick's directed APSP via bridging sets

Zwick solved all-pairs shortest paths in directed graphs with small integer edge weights in $\tilde{O}(n^{2+\mu})$ time, where $\omega(1,\mu,1) = 1 + 2\mu$, giving $O(n^{2.575})$ with Coppersmith's rectangular matrix multiplication, by sampling bridging sets and multiplying rectangular matrices.

**Theorem (Zwick, 2002).** Let $\omega(1, r, 1)$ denote the exponent of multiplying an $n \times n^{r}$ matrix by an $n^{r} \times n$ matrix over the integers, and let $\omega = \omega(1,1,1)$. Let $G = (V, E)$ be a directed graph with $n = |V|$ vertices and integer edge weights $w(e) \in \{-M, \dots, M\}$ for an integer $M \ge 1$, and let $\delta(u, v) \in \mathbb{Z} \cup \{+\infty\}$ be the shortest-path distance. Work on a word RAM with words of $\Theta(\log n)$ bits, $\tilde{O}$ hiding polylogarithmic factors in $n$, and for $0 \le t < 3 - \omega$ let $\mu = \mu(t)$ satisfy $\omega(1, \mu, 1) = 1 + 2\mu - t$.

(1) *Randomized version (Theorem 4.4).* If $G$ has no directed cycle of negative total weight and $M = n^{t}$ with $0 \le t < 3 - \omega$, there is a randomized algorithm running in time $\tilde{O}(n^{2 + \mu(t)})$ that computes all distances $\delta(u, v)$ correctly with high probability, together with witness information from which shortest paths can be read off as in the source.

(2) *Deterministic version (Theorem 7.3).* If $G$ has no directed cycle of nonpositive total weight (zero-weight cycles are excluded) and $M = n^{t}$ as in (1), there is a deterministic algorithm with the same running time computing all distances and a representation of shortest paths.

(3) In particular, for $M = O(1)$ the running time is $\tilde{O}(n^{2+\mu})$ with $\omega(1, \mu, 1) = 1 + 2\mu$, and Coppersmith's bounds on rectangular matrix multiplication give $\mu < 0.575$, hence time $O(n^{2.575})$; using only square matrix multiplication the running time is $\tilde{O}(M^{1/(4-\omega)}\, n^{2 + 1/(4-\omega)})$ for $1 \le M < n^{3 - \omega}$.

For unweighted directed graphs the source has a separate deterministic result (its Theorem 6.7), which is not used here.

## Expansion

Distances are obtained by repeated *distance products* $(A \star B)_{uv} = \min_w (A_{uw} + B_{wv})$, each extending paths by more edges. The key observation is that in iteration $i$ only paths with about $(3/2)^{i}$ edges remain to be found, and the algorithm only needs a set $B_i$ of about $(2/3)^{i} n \log n$ vertices that hits the specific witness paths (or path segments) of the current iteration, those whose middle portions the algorithm will use to extend the distances, rather than every shortest path; a random set of that size has this property with high probability (a *bridging set*), so it suffices to take the distance product of an $n \times |B_i|$ matrix by a $|B_i| \times n$ matrix. A distance product of matrices with entries in $\{-M', \dots, M'\}$ reduces to an ordinary integer product by Yuval's encoding $a \mapsto (n+1)^{M' - a}$, costing a factor $\tilde{O}(M')$; at iteration $i$ the relevant entries are bounded by $M (3/2)^{i}$. Balancing the rectangular products against the iterations gives the exponent $2 + \mu(t)$. Witnesses for the products, computed with a polylogarithmic overhead, give the shortest paths. In the deterministic version the bridging sets are constructed by a greedy hitting-set argument over the witness paths computed so far; the source states this version under the stronger hypothesis that there are no nonpositive cycles, which guarantees that the witness paths are simple and bounded in length.

A formalization needs distance products and their correctness for path extension, the bridging-set lemma for paths of a given length, Yuval's reduction of bounded distance products to integer matrix products, witness computation, and the running-time balance.

Key unstated prerequisites needed before this node is ready for formalization:

- Distance product and the identity that $D^{\star r}$ gives shortest-path weights over paths with at most $r$ edges.
- Bridging-set lemma: a set hitting the chosen witness paths (segments) with between $s$ and $3s/2$ edges suffices to extend the computed distances; a random set of size $O((n/s)\log n)$ has this property with high probability, and under the hypothesis of no nonpositive cycles such a set can be found deterministically.
- Yuval's reduction: the distance product of $n \times m$ and $m \times n$ matrices with entries in $\{-M', \dots, M'\} \cup \{+\infty\}$ is computable with one integer product of matrices with $O(M' \log n)$-bit entries.
- Witnesses for Boolean and distance products in time larger by a polylogarithmic factor.

## Depends on

None.

## Proof depends on

- [One min-plus multiplication extends shortest paths by one edge](matrix-accumulate-edge-bounded.md)

## Sources

- U. Zwick, "All pairs shortest paths using bridging sets and rectangular matrix multiplication", Journal of the ACM 49(3) (2002), 289–317, [https://doi.org/10.1145/567112.567114](https://doi.org/10.1145/567112.567114) (Theorem 4.4 (randomized algorithm for graphs without negative cycles), Theorem 6.7 (unweighted directed graphs) and Theorem 7.3 (deterministic algorithm, assuming no nonpositive cycles), with the bounds for $M = n^{t}$ and via square matrix multiplication stated in Section 1).
