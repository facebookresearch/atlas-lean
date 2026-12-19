# Deng's extremal Estrada index theorem for trees

Among trees with $n$ vertices, the Estrada index $\sum_i e^{\lambda_i}$ of the adjacency spectrum is minimized uniquely by the path and maximized uniquely by the star.

For a finite simple graph $G$ with adjacency eigenvalues $\lambda_1,\dots,\lambda_n$ (with multiplicity) the Estrada index is $EE(G)=\sum_{i=1}^{n}e^{\lambda_i}=\operatorname{tr}e^{A}$. For every tree $T$ on $n\ge1$ vertices,

$$EE(P_n)\le EE(T)\le EE(K_{1,n-1}),$$

where $EE(P_n)=\sum_{j=1}^{n}\exp\big(2\cos\tfrac{\pi j}{n+1}\big)$ and, for $n\ge2$, $EE(K_{1,n-1})=n-2+2\cosh\sqrt{n-1}$. For $n\ge4$ equality on the left holds iff $T\cong P_n$ and on the right iff $T\cong K_{1,n-1}$; for $n\le3$ the path and the star coincide.

## Context

Graduate spectral graph theory. The Estrada index measures the folding degree of long-chain molecules and the subgraph centrality of networks. Note the order is the reverse of the energy ordering: the star has the largest Estrada index but the smallest energy among trees. De la Peña, Gutman and Rada conjectured both extremes. The bound $EE(G)\le n-2+2\cosh\sqrt m$ for connected bipartite graphs with $n$ vertices and $m$ edges, which for trees ($m=n-1$) is the right-hand inequality, goes back to de la Peña, Gutman and Rada; Zhao and Jia proved that among trees equality holds only for the star (their Corollary 1). Deng proved both extremes with their uniqueness (his Theorem 5), and Das and Lee independently proved the minimality of the path.

## Depends on

None.

## Proof depends on

None.

## Proof sketch

Expand $EE(T)=\sum_{k\ge0}M_k(T)/k!$ with $M_k=\operatorname{tr}A^k$ the number of closed walks of length $k$. Trees are bipartite, so $M_{2k+1}=0$, and $M_2=2(n-1)$ for every tree. Key lemma (quasi-order): for every tree $T$ and every $k\ge1$, $M_{2k}(P_n)\le M_{2k}(T)\le M_{2k}(K_{1,n-1})$, proved by transformations that move a pendant branch and change closed-walk counts monotonically. Strictness comes from $M_4=2\sum_vd_v^2-2(n-1)$ for trees together with $\sum_vd_v^2=\sum_v(d_v-2)^2+4n-8$: the path uniquely minimizes and the star uniquely maximizes $\sum_v(d_v-2)^2$ among trees.

## Sources

- Hanyuan Deng, *A proof of a conjecture on the Estrada index*, MATCH Communications in Mathematical and in Computer Chemistry 62(3) (2009) 599–606, Theorem 5.
- José Antonio de la Peña, Ivan Gutman and Juan Rada, *Estimating the Estrada index*, Linear Algebra and its Applications 427(1) (2007) 70–76. <https://doi.org/10.1016/j.laa.2007.06.020>
- Haixing Zhao and Yuanyuan Jia, *On the Estrada index of bipartite graph*, MATCH Communications in Mathematical and in Computer Chemistry 61(2) (2009) 495–501, Theorem 1 and Corollary 1.
- Kinkar Ch. Das and Sang-Gu Lee, *On the Estrada index conjecture*, Linear Algebra and its Applications 431(8) (2009) 1351–1359. <https://doi.org/10.1016/j.laa.2009.05.007>
