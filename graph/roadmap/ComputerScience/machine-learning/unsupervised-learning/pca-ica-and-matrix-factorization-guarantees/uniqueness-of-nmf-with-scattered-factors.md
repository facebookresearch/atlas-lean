# Essential uniqueness of NMF with two sufficiently scattered factors

Let $m,n,r$ be integers with $2\le r\le\min(m,n)$. Suppose
$X=WH^\top$ is a nonnegative matrix factorization (NMF), where
$W\in\mathbb R_{\ge 0}^{m\times r}$ and $H\in\mathbb R_{\ge 0}^{n\times r}$
both have full column rank $r$ and both are sufficiently scattered.

For every $\widetilde W\in\mathbb R_{\ge 0}^{m\times r}$ and
$\widetilde H\in\mathbb R_{\ge 0}^{n\times r}$ with $X=\widetilde W\widetilde H^\top$,
there are an $r\times r$ permutation matrix $\Pi$ and an $r\times r$ diagonal matrix $D$
with strictly positive diagonal entries such that

$$
\widetilde W=W\Pi D,\qquad \widetilde H=H\Pi D^{-1}.
$$

Thus the two factors use the same column permutation and reciprocal column scalings.
No scattering condition is imposed on the competing pair.

## Depends on

- [Rank of a matrix](../../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-a-matrix/rank.md)
- [Nonnegative rank of a matrix](../non-negative-matrix-factorization/nonneg-rank.md) (factorizations of a given inner dimension)
- [The sufficiently scattered condition for a nonnegative matrix](sufficiently-scattered-matrix.md)

## Proof depends on

- [Cone parametrization of exact nonnegative factorizations](cone-parametrization-of-nmf.md)
- [Orthogonality of unit generators between the scattering cone and its dual](orthogonality-between-scattering-cones.md)
- Reversal of inclusion under duality, $K_1\subseteq K_2\Rightarrow K_2^*\subseteq K_1^*$: from $\mathcal C\subseteq K(W^\top)$ it gives $K(W^\top)^*\subseteq\mathcal C^*$, so $\mathcal C\subseteq K(H^\top)\subseteq K(Q)\subseteq K(W^\top)^*\subseteq\mathcal C^*$ for the matrix $Q$ of the cone parametrization, and the same chain holds after scaling the columns of $Q$ to unit norm.

## See also

- [Essential uniqueness of NMF when both factors are separable](../non-negative-matrix-factorization/eq-of-is-separable.md)

## Sources

- K. Huang, [*Constrained Matrix and Tensor Factorization: Theory, Algorithms, and Applications*](https://conservancy.umn.edu/server/api/core/bitstreams/8d14594b-507c-4856-8b94-1498c67435a3/content), University of Minnesota PhD dissertation (2016), pp. 8–10, Definition 2.1 (rank and positive scaling), §2.3.1, Definition 2.5 and Theorem 2.4, pp. 17–18 (boundary condition and proof for $r<\min(m,n)$).
- X. Fu, K. Huang and N. D. Sidiropoulos, [*On Identifiability of Nonnegative Matrix Factorization*](https://web.engr.oregonstate.edu/~fuxia/fu2018letter.pdf), IEEE Signal Processing Letters 25(3) (2018), author-hosted journal copy, §§I–II, pp. 328–329, Definitions 1 and 3 and the paragraph after Definition 3 (plain NMF, including $r=\min(m,n)$). That paragraph credits the following paper.
- K. Huang, N. D. Sidiropoulos and A. Swami, [*Non-Negative Matrix Factorization Revisited: Uniqueness and Algorithm for Symmetric Decomposition*](https://doi.org/10.1109/TSP.2013.2285514), IEEE Transactions on Signal Processing 62(1) (2014), pp. 211–224 (not read; unverified).
