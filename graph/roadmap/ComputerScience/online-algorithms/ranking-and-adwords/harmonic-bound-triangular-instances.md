# Harmonic upper bound for deterministic algorithms on permuted triangular instances

For $n \ge 1$ and a permutation $\sigma$ of $[n]$, let $\mathcal{T}_\sigma$ be the upper-triangular instance in which the $k$-th arriving vertex is adjacent to the offline vertices $\sigma(k), \sigma(k+1), \dots, \sigma(n)$; it has a perfect matching. The $k$-th arrival reveals its neighbours as the list of $\sigma(k), \dots, \sigma(n)$ in increasing order of label, a fixed encoding of the revealed column of the adjacency matrix (this page's convention), so the list gives an online algorithm the neighbour set and not the order given by $\sigma$. For every deterministic online algorithm $A$ and every $0 \le s \le n$, the average over all $n!$ permutations $\sigma$ of the size of $A$'s matching on $\mathcal{T}_\sigma$ is at most $n - s(H_n - H_s)$, where $H_k$ is the $k$-th harmonic number.

## Proof sketch

Whatever $A$ does, the vertex it matches at step $k$ is the one the next arrival needs with probability depending only on how many candidates remain; a counting argument over $\sigma$ shows that after $n - s$ steps the expected number of usable remaining offline vertices drops as in the harmonic sum.

## Depends on

- [Deterministic online bipartite matching algorithm](../online-bipartite-matching/online-matcher.md)
- [Number of arrivals an online matcher matches](../online-bipartite-matching/matched.md)

## Sources

- R. M. Karp, U. V. Vazirani and V. V. Vazirani, "An Optimal Algorithm for On-line Bipartite Matching", Proceedings of the 22nd ACM Symposium on Theory of Computing (STOC), 1990, Section 2, "Problem Statement" (p. 352), for the online model: the adjacency matrix is revealed column by column, one column per arriving vertex.
