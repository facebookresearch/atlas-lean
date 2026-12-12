# Anderson-Morley Bound on the Laplacian Spectral Radius

The largest Laplacian eigenvalue of a graph with at least one edge is at most the maximum of $d_u+d_v$ over its edges $uv$; for connected graphs equality holds exactly for bipartite semiregular graphs.

Let $G=(V,E)$ be a finite simple graph with at least one edge, let $d_v$ be the degree of $v\in V$, let $L=D-A$ be its Laplacian matrix, and let $\mu_1(G)$ be the largest eigenvalue of $L$. Then

$$
\mu_1(G)\le\max\left\lbrace d_u+d_v : uv\in E\right\rbrace .
$$

If moreover $G$ is connected, equality holds if and only if $G$ is bipartite semiregular: there is a bipartition $V=X\cup Y$ with every edge joining $X$ to $Y$, and integers $a,b\ge 1$ such that every vertex of $X$ has degree $a$ and every vertex of $Y$ has degree $b$ (the case $a=b$, regular bipartite graphs, included).

## Context
Laplacian spectra of molecular graphs enter resistance-based descriptors, the Laplacian energy and vibrational models, and this bound controls the top of that spectrum by a purely local bond quantity. It sharpens the classical estimate by twice the maximum degree.

## Depends on
None.

## Proof depends on
None.

## Expansion
Let $Q=D+A$ be the signless Laplacian; for every vector $x$ one has $x^{\top}Lx\le|x|^{\top}Q|x|$, where $|x|$ is taken entrywise, so $\mu_1(L)\le\mu_1(Q)$. Writing $Q=RR^{\top}$ with $R$ the unsigned vertex-edge incidence matrix, $Q$ and $R^{\top}R=2I+A(\mathcal{L}(G))$ share their nonzero eigenvalues, where $\mathcal{L}(G)$ is the line graph, and the spectral radius of the nonnegative matrix $R^{\top}R$ is at most its maximum row sum $2+(d_u-1)+(d_v-1)=d_u+d_v$. For connected $G$, equality needs $\mu_1(L)=\mu_1(Q)$, which by Perron-Frobenius holds iff $G$ is bipartite, and equality in the row-sum bound for the irreducible matrix $R^{\top}R$, which holds iff $d_u+d_v$ is constant on edges; on a connected bipartite graph this forces the degrees to be constant on each side, and conversely the vector equal to $a$ on $X$ and $b$ on $Y$ is a positive eigenvector of $Q$ with eigenvalue $a+b$. Prerequisites include the Perron-Frobenius theorem for irreducible nonnegative symmetric matrices with its equality case for row sums, the shared nonzero spectrum of $RR^{\top}$ and $R^{\top}R$, and the similarity of $L$ and $Q$ for bipartite graphs.

## Sources
- W. N. Anderson, T. D. Morley, Eigenvalues of the Laplacian of a graph, Linear and Multilinear Algebra 18 (1985) 141-145. [doi:10.1080/03081088508817681](https://doi.org/10.1080/03081088508817681)
