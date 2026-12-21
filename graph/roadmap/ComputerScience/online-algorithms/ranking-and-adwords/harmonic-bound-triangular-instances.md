# Harmonic upper bound for deterministic algorithms on permuted triangular instances

For $n \ge 1$ and a permutation $\sigma$ of $[n]$, let $\mathcal{T}_\sigma$ be the upper-triangular instance in which the $k$-th arriving vertex is adjacent to the offline vertices $\sigma(k), \sigma(k+1), \dots, \sigma(n)$; it has a perfect matching. For every deterministic online algorithm $A$ and every $0 \le s \le n$, the average over all $n!$ permutations $\sigma$ of the size of $A$'s matching on $\mathcal{T}_\sigma$ is at most $n - s(H_n - H_s)$, where $H_k$ is the $k$-th harmonic number.

## Depends on

- [Deterministic online bipartite matching algorithm](../online-bipartite-matching/online-matcher.md)
- [Number of arrivals an online matcher matches](../online-bipartite-matching/matched.md)
- [Perfect matchings of a sequence of arrivals](../online-bipartite-matching/is-perfect.md)
- [Higher-order harmonic numbers](../../../NumberTheory/special-numbers/harmonic-numbers/higher-harmonic.md) (order $1$)

## Sources

- R. M. Karp, U. V. Vazirani and V. V. Vazirani, "An Optimal Algorithm for On-line Bipartite Matching", Proceedings of the 22nd ACM Symposium on Theory of Computing (STOC), 1990, Section 3 (proceedings p. 357), <https://ics.uci.edu/~vazirani/KVV.pdf>: the permuted upper-triangular instances (the definition before Lemma 13) and Lemma 13, by which a greedy deterministic algorithm on a uniformly random such instance matches as many vertices in expectation as RANDOM on the unpermuted one. The paper does not state the bound $n - s(H_n - H_s)$; it gives the expected size of RANDOM's matching on the unpermuted instance as $n(1 - 1/e) + o(n)$ (Lemma 16).
