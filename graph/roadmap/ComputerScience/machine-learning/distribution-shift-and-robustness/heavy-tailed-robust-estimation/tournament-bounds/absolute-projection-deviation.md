# Uniform deviation of absolute projections

Let $d,k\ge 1$ be integers. Let $Y_1,\ldots,Y_k$ be independent copies of
a mean-zero random vector $Y\in\mathbb R^d$ with finite covariance matrix
$\Lambda$. For a Euclidean unit vector $u$ set
$h(u)=\mathbb E|\langle Y,u\rangle|$. Then

$$
\mathbb E\sup_{\|u\|_2=1}
\sum_{j=1}^k\bigl(|\langle Y_j,u\rangle|-h(u)\bigr)
\le 2\sqrt{k\operatorname{Tr}(\Lambda)},
$$

where $\operatorname{Tr}$ denotes the trace. The supremum is one-sided:
the absolute value applies to each projection, not to the centered sum.

## Depends on

- [Mean Vector](../../../../../Probability/moments/variances-and-covariances/covariance-matrices/mean-vector.md)
- [Covariance matrix of a random vector](../../../../../Probability/moments/variances-and-covariances/covariance-matrices/cov-matrix.md)

## Proof depends on

- Symmetrization with an independent copy of the sample and independent uniform signs for the absolute projections.
- [Empirical Rademacher complexity](../../../generalization-bounds-and-concentration/rademacher-complexity/rademacher-complexity.md)
- [The contraction lemma](../../../generalization-bounds-and-concentration/rademacher-complexity/rademacher-complexity-coord-map-le.md)

## Sources

- S. B. Hopkins, *Mean estimation with sub-Gaussian rates in polynomial time*, [arXiv:1809.07425v4](https://arxiv.org/abs/1809.07425v4) (2019), Lemma 2.12 for the hypotheses and Appendix A, proof of Lemma 2.12, pp. 30–31, for the centered supremum and its bound.
- Y. Cherapanamjeri, N. Flammarion and P. L. Bartlett, [*Fast mean estimation with sub-Gaussian rates*](https://proceedings.mlr.press/v99/cherapanamjeri19b/cherapanamjeri19b.pdf), COLT 2019, PMLR 99, Appendix B, proof of Lemma 17, PDF pp. 15–16, for the independent-copy comparison, contraction and second moment of the signed sum.
