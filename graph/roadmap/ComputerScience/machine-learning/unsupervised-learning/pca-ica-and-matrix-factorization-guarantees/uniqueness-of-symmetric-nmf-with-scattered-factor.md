# Uniqueness of symmetric NMF with a sufficiently scattered factor

Let $m,r$ be integers with $2\le r\le m$. Let $W\in\mathbb R_{\ge 0}^{m\times r}$
have full column rank $r$ and be sufficiently scattered. For the symmetric nonnegative
matrix factorization $X=WW^\top$, every $\widetilde W\in\mathbb R_{\ge 0}^{m\times r}$
with $X=\widetilde W\widetilde W^\top$ satisfies

$$
\widetilde W=W\Pi
$$

for some $r\times r$ permutation matrix $\Pi$. Only the order of the columns can change,
not their scales.

## Depends on

- [Rank of a matrix](../../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-a-matrix/rank.md)
- [Nonnegative rank of a matrix](../non-negative-matrix-factorization/nonneg-rank.md) (factorizations of a given inner dimension)
- [The sufficiently scattered condition for a nonnegative matrix](sufficiently-scattered-matrix.md)

## Proof depends on

- [Cone parametrization of exact nonnegative factorizations](cone-parametrization-of-nmf.md)
- [Orthogonality of unit generators between the scattering cone and its dual](orthogonality-between-scattering-cones.md)
- Reversal of inclusion under duality, $K_1\subseteq K_2\Rightarrow K_2^*\subseteq K_1^*$: from $\mathcal C\subseteq K(W^\top)$ it gives $K(W^\top)^*\subseteq\mathcal C^*$, so $\mathcal C\subseteq K(W^\top)\subseteq K(Q)\subseteq K(W^\top)^*\subseteq\mathcal C^*$ for the matrix $Q$ of the cone parametrization, and the same chain holds after scaling the columns of $Q$ to unit norm.

## Sources

- K. Huang, [*Constrained Matrix and Tensor Factorization: Theory, Algorithms, and Applications*](https://conservancy.umn.edu/server/api/core/bitstreams/8d14594b-507c-4856-8b94-1498c67435a3/content), University of Minnesota PhD dissertation (2016), Chapter 6, pp. 106–108, §6.1, Definition 6.1 (permutation only), Lemma 6.1 and Theorem 6.2 (rank assumption, cone criterion and sufficient condition).
- K. Huang, N. D. Sidiropoulos and A. Swami, [*Non-Negative Matrix Factorization Revisited: Uniqueness and Algorithm for Symmetric Decomposition*](https://doi.org/10.1109/TSP.2013.2285514), IEEE Transactions on Signal Processing 62(1) (2014), pp. 211–224 (not read; unverified).
