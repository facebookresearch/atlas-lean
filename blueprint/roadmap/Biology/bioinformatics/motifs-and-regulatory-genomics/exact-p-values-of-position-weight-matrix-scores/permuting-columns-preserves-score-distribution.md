# Permuting columns preserves score distribution

This page concerns position weight matrices whose columns are rearranged, as is done before a dynamic program to speed it up. It asks whether such a rearrangement changes the probability of each score under an i.i.d. background.

**Setting.** Let $M$ be a real position weight matrix of length $m$ over a finite alphabet $\Sigma$, where $M(k,x)$ is the score of letter $x$ at position $k$, and let letters be drawn i.i.d. from a background distribution $p$ on $\Sigma$, so a word $u=u_1\cdots u_m$ has probability $p(u)=p(u_1)\cdots p(u_m)$. Its score is $\mathrm{Score}(u,M)=\sum_{k=1}^{m}M(k,u_k)$. Let $Q(M,s)$ be the probability that a random word of length $m$ has score $s$ under $M$. A matrix $N$ of length $m$ is obtained from $M$ by permuting its columns if there is a permutation $\pi$ of $\{1,\dots,m\}$ with $N(\pi_i,x)=M(i,x)$ for every position $i$ and every letter $x\in\Sigma$.

**Lemma.** Permuting the columns of $M$ leaves the score distribution unchanged: if $N$ is obtained from $M$ by permuting its columns, then $Q(M,s)=Q(N,s)$ for every score $s$.

## Depends on

- [Score of a site under a position weight matrix](../position-weight-matrices/score.md)
- [Background score distribution of an integer matrix](../position-weight-matrices/score-dist.md)

## Proof depends on

- [Score of a site under a position weight matrix](../position-weight-matrices/score.md)
- [Background score distribution of an integer matrix](../position-weight-matrices/score-dist.md)

## Sources

- H. Touzet and J.-S. Varré, "Efficient and accurate P-value computation for Position Weight Matrices", Algorithms for Molecular Biology 2 (2007) 15. <https://doi.org/10.1186/1748-7188-2-15>, PMCID PMC2238751. Lemma 6.
