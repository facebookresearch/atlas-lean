# Deng's extremal Estrada index theorem for trees

Among trees with $n$ vertices, the Estrada index $\sum_i e^{\lambda_i}$ of the adjacency spectrum is minimized uniquely by the path and maximized uniquely by the star.

For a finite simple graph $G$ with adjacency eigenvalues $\lambda_1,\dots,\lambda_n$ (with multiplicity) the Estrada index is $EE(G)=\sum_{i=1}^{n}e^{\lambda_i}=\operatorname{tr}e^{A}$. For every tree $T$ on $n\ge1$ vertices,

$$EE(P_n)\le EE(T)\le EE(K_{1,n-1}),$$

where $EE(P_n)=\sum_{j=1}^{n}\exp\big(2\cos\tfrac{\pi j}{n+1}\big)$ and, for $n\ge2$, $EE(K_{1,n-1})=n-2+2\cosh\sqrt{n-1}$. For $n\ge4$ equality on the left holds iff $T\cong P_n$ and on the right iff $T\cong K_{1,n-1}$; for $n\le3$ the path and the star coincide.

## Context

Graduate spectral graph theory. The Estrada index measures the folding degree of long-chain molecules and the subgraph centrality of networks. Note the order is the reverse of the energy ordering: the star has the largest Estrada index but the smallest energy among trees. The minimality of the path was proved by Deng (2009) and, independently, by Das and Lee (2009); the star upper bound follows from the closed-walk inequality $M_{2k}(T)\le M_{2k}(K_{1,n-1})$ in the Expansion.

## Depends on

None.

## Proof depends on

None.

## Expansion

Expand $EE(T)=\sum_{k\ge0}M_k(T)/k!$ with $M_k=\operatorname{tr}A^k$ the number of closed walks of length $k$. Trees are bipartite, so $M_{2k+1}=0$, and $M_2=2(n-1)$ for every tree. Key lemma (quasi-order): for every tree $T$ and every $k\ge1$, $M_{2k}(P_n)\le M_{2k}(T)\le M_{2k}(K_{1,n-1})$, proved by transformations that move a pendant branch and change closed-walk counts monotonically. Strictness comes from $M_4=2\sum_vd_v^2-2(n-1)$ for trees together with $\sum_vd_v^2=\sum_v(d_v-2)^2+4n-8$: the path uniquely minimizes and the star uniquely maximizes $\sum_v(d_v-2)^2$ among trees. Lean ingredients: closed-walk counts as traces, the exponential trace series, the branch-moving lemma for walk counts, and the explicit spectra of paths and stars.

## Sources

- Hanyuan Deng, *A proof of a conjecture on the Estrada index*, MATCH Communications in Mathematical and in Computer Chemistry 62 (2009) 599–606.
- Kinkar Ch. Das and Sang-Gu Lee, *On the Estrada index conjecture*, Linear Algebra and its Applications 431(8) (2009) 1351–1359. <https://doi.org/10.1016/j.laa.2009.05.007>
