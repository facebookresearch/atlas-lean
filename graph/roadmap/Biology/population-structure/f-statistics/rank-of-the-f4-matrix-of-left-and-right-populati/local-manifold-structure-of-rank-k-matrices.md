# Local manifold structure of rank-k matrices

Let $n,r\ge1$ and $0\le k\le\min(n,r)$, and let $F$ be a real $n\times r$ matrix of rank exactly $k$. Write $M_{\le k}$ and $M_k$ for the sets of real $n\times r$ matrices of rank at most $k$ and exactly $k$.

[Permute the rows and columns](../../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-block-matrices-and-the-fixed-rank-locus/exists-is-unit-det-submatrix-of-rank-eq.md) so that the leading $k\times k$ block of $F$ is invertible. In this order write $G=\begin{pmatrix}A&B\\C&D\end{pmatrix}$, with $A$ of size $k\times k$. The matrices $G$ with $A$ invertible form an [open neighbourhood](../../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-block-matrices-and-the-fixed-rank-locus/is-open-set-of-is-unit-det-to-blocks.md) $U$ of $F$.

- **Block criterion.** For every $G\in U$, the [rank formula](../../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-block-matrices-and-the-fixed-rank-locus/rank-from-blocks-of-is-unit-det.md) is $\operatorname{rank}G=k+\operatorname{rank}(D-CA^{-1}B)$. The rank is exactly $k$ [if and only if the Schur complement vanishes](../../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-block-matrices-and-the-fixed-rank-locus/rank-from-blocks-eq-card-iff.md).
- **Local structure.** On this chart [rank at most $k$ is equivalent to rank exactly $k$](../../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-block-matrices-and-the-fixed-rank-locus/rank-le-iff-rank-eq-of-is-unit-det-to-bl.md). The common set $M_{\le k}\cap U=M_k\cap U$ is the graph of the smooth map $(A,B,C)\mapsto CA^{-1}B$ over the open set of triples with $A$ invertible. The parameter space and the [smooth embedded submanifold $M_k$](../../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-block-matrices-and-the-fixed-rank-locus/exists-local-graph.md) both have dimension $k(n+r-k)$. The [normal space at $F$](../../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-block-matrices-and-the-fixed-rank-locus/finrank-normal-space.md) consists of the matrices $Y$ with $F^{\mathsf T}Y=0$ and $YF^{\mathsf T}=0$ and has dimension $(n-k)(r-k)$.

The chart includes $k=0$ (the empty block has determinant $1$) and $k=\min(n,r)$ (the block $D$ has no rows or no columns).

For $n=r=2$ and $k=1$, $M_1$ near any rank-one matrix is the hypersurface $\{\det G=0\}$, of [dimension $3$ and codimension $1$](../../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-block-matrices-and-the-fixed-rank-locus/finrank-normal-space-tangent-space-two-t.md).

## Sources

- E. Harney, N. Patterson, D. Reich and J. Wakeley, *Assessing the performance of qpAdm: a statistical tool for studying population admixture*, Genetics 217(4) (2021), iyaa045, <https://pmc.ncbi.nlm.nih.gov/articles/PMC8049561/> (rank of f4 matrices; background).
