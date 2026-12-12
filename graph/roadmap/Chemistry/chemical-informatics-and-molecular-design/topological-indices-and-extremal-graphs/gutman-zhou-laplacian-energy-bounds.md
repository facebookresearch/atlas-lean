# Gutman-Zhou Bounds on Laplacian Energy

The Laplacian energy of a graph with $n$ vertices and $m$ edges lies between $2\sqrt{M}$ and $\sqrt{2Mn}$, where $M$ is $m$ plus half the sum of the squared deviations of the vertex degrees from the average degree $2m/n$.

Let $G$ be a finite simple graph with $n\ge 1$ vertices, $m$ edges and vertex degrees $d_1,\dots,d_n$, and let $\mu_1,\dots,\mu_n$ be the eigenvalues of its Laplacian $L=D-A$, listed with multiplicity. Define the Laplacian energy and the auxiliary quantity

$$
LE(G)=\sum_{i=1}^{n}\left|\mu_i-\frac{2m}{n}\right|,\qquad M=m+\frac12\sum_{i=1}^{n}\left(d_i-\frac{2m}{n}\right)^2 .
$$

Then

$$
2\sqrt{M}\le LE(G)\le\sqrt{2Mn}.
$$

## Context
Laplacian energy transfers the Huckel total pi-electron energy concept to the Laplacian spectrum, and these bounds control it by the bond count and the degree variance. They parallel the McClelland bounds for the ordinary graph energy.

## Depends on
None.

## Proof depends on
None.

## Expansion
Put $\gamma_i=\mu_i-2m/n$. Since $\operatorname{tr}L=2m$ one has $\sum_i\gamma_i=0$, and since $\operatorname{tr}L^2=\sum_i d_i^2+2m$ one gets $\sum_i\gamma_i^2=\sum_i d_i^2+2m-4m^2/n=2M$. The upper bound is Cauchy-Schwarz: $LE(G)=\sum_i|\gamma_i|\le\sqrt{n\sum_i\gamma_i^2}=\sqrt{2Mn}$. For the lower bound, $LE(G)^2=\sum_i\gamma_i^2+\sum_{i\neq j}|\gamma_i\gamma_j|\ge\sum_i\gamma_i^2+\left|\sum_{i\neq j}\gamma_i\gamma_j\right|$, and $\sum_{i\neq j}\gamma_i\gamma_j=\left(\sum_i\gamma_i\right)^2-\sum_i\gamma_i^2=-2M$, so $LE(G)^2\ge 4M$. Prerequisites include the trace identities for $L$ and $L^2$ in terms of degrees, the spectral theorem for real symmetric matrices, and the Cauchy-Schwarz and triangle inequalities for finite sums.

## Sources
- I. Gutman, B. Zhou, Laplacian energy of a graph, Linear Algebra and its Applications 414 (2006) 29-37. [doi:10.1016/j.laa.2005.09.008](https://doi.org/10.1016/j.laa.2005.09.008)
