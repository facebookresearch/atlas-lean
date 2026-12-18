# Hong Upper Bound on the Spectral Radius

The adjacency spectral radius of a connected graph with $n$ vertices and $m$ edges is at most $\sqrt{2m-n+1}$, with equality exactly for the star $K_{1,n-1}$ and the complete graph $K_n$.

Let $G$ be a finite simple connected graph with $n\ge 2$ vertices and $m$ edges, and let $\lambda_1(G)$ be the largest eigenvalue of its adjacency matrix. Then $2m-n+1\ge n-1\ge 1$ and

$$
\lambda_1(G)\le\sqrt{2m-n+1},
$$

with equality if and only if $G\cong K_{1,n-1}$ or $G\cong K_n$.

## Context
In Huckel molecular orbital theory the adjacency spectral radius gives the energy of the most bonding orbital, so this bound limits it by the numbers of atoms and bonds. It improves the elementary estimate $\sqrt{2m}$ for connected structures.

## Depends on
None.

## Proof depends on
None.

## Expansion
Let $x$ be the positive unit Perron eigenvector, so $\lambda_1x_i=\sum_{j\sim i}x_j$. By Cauchy-Schwarz, $\lambda_1^2x_i^2\le d_i\sum_{j\sim i}x_j^2=d_i\left(1-x_i^2-\sum_{j\not\sim i,\,j\neq i}x_j^2\right)\le d_i(1-x_i^2)-\sum_{j\not\sim i,\,j\neq i}x_j^2$, using $d_i\ge 1$. Summing over $i$ and using that each $j$ is a non-neighbor of exactly $n-1-d_j$ other vertices gives $\lambda_1^2\le 2m-\sum_jd_jx_j^2-\sum_j(n-1-d_j)x_j^2=2m-n+1$. Equality forces $d_i=1$ for every vertex having a non-neighbor (all $x_j>0$) together with equality in Cauchy-Schwarz, so every vertex is either adjacent to all others or a leaf, and the only connected such graphs are $K_n$ and $K_{1,n-1}$, both of which attain the bound. Prerequisites include the Perron-Frobenius theorem for connected graphs (a positive eigenvector for the spectral radius), Cauchy-Schwarz for finite sums, and the classification of graphs in which every vertex is dominating or pendant.

## Sources
- Y. Hong (Hong Yuan), A bound on the spectral radius of graphs, Linear Algebra and its Applications 108 (1988) 135-139. [doi:10.1016/0024-3795(88)90183-8](https://doi.org/10.1016/0024-3795%2888%2990183-8)
