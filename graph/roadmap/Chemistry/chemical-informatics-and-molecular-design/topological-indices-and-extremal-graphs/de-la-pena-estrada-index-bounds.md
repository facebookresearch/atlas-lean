# de la Pena-Gutman-Rada Bounds on the Estrada Index

Every graph with $n$ vertices and $m$ edges satisfies $\sqrt{n^2+4m}\le EE(G)\le n-1+e^{\sqrt{2m}}$ for its Estrada index $EE(G)$, and equality in either bound holds only for the edgeless graph.

Let $G$ be a finite simple graph with $n\ge 1$ vertices and $m$ edges, and let $\lambda_1,\dots,\lambda_n$ be the eigenvalues of its adjacency matrix, listed with multiplicity. The Estrada index is

$$
EE(G)=\sum_{i=1}^{n}e^{\lambda_i}.
$$

Then

$$
\sqrt{n^2+4m}\le EE(G)\le n-1+e^{\sqrt{2m}},
$$

and equality holds in the lower bound if and only if $m=0$, and in the upper bound if and only if $m=0$; in both cases $EE(G)=n$.

## Context
The Estrada index sums the subgraph centralities of all atoms and has been used to model the degree of folding of long-chain molecules such as proteins. These bounds estimate it from the numbers of atoms and bonds alone.

## Depends on
None.

## Proof depends on
None.

## Expansion
Let $M_k=\sum_i\lambda_i^k$ be the spectral moments; $M_k$ counts closed walks of length $k$, so $M_k\ge 0$, with $M_0=n$, $M_1=0$, $M_2=2m$. For the lower bound, $EE(G)^2=\sum_i e^{2\lambda_i}+2\sum_{i<j}e^{\lambda_i+\lambda_j}$; the first sum is $\sum_k 2^kM_k/k!\ge n+4m$, and by the arithmetic-geometric mean inequality the second is at least $n(n-1)$ because $\prod_{i<j}e^{\lambda_i+\lambda_j}=e^{(n-1)M_1}=1$. For the upper bound, $M_k\le\sum_i|\lambda_i|^k\le(2m)^{k/2}$ for $k\ge 2$, so $EE(G)\le n+\sum_{k\ge 2}(2m)^{k/2}/k!=n-1-\sqrt{2m}+e^{\sqrt{2m}}$. If $m>0$ then $M_4>0$ makes the lower estimate strict and the dropped term $\sqrt{2m}$ makes the upper estimate strict. Prerequisites include the closed-walk interpretation of spectral moments, the power series of the exponential on a symmetric matrix, the arithmetic-geometric mean inequality, and the inequality between the $\ell^k$ and $\ell^2$ norms.

## Sources
- J. A. de la Pena, I. Gutman, J. Rada, Estimating the Estrada index, Linear Algebra and its Applications 427 (2007) 70-76. [doi:10.1016/j.laa.2007.06.020](https://doi.org/10.1016/j.laa.2007.06.020)
