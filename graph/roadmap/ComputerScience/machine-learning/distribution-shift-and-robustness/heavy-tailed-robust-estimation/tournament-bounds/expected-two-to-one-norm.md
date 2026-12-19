# Expected two-to-one norm of a random matrix

Let $k,d$ be positive integers. Form a real $k\times d$ matrix $M$ with
rows $Y_1^\top,\ldots,Y_k^\top$, where the $Y_j$ are independent copies
of a random vector $Y\in\mathbb R^d$ with $\mathbb E Y=0$ and finite
covariance matrix $\Lambda=\mathbb E[YY^\top]$. Its two-to-one norm is

$$
\|M\|_{2\to 1}=\max_{\|u\|_2=1}\sum_{j=1}^k|\langle Y_j,u\rangle|.
$$

Writing $\operatorname{Tr}(\Lambda)$ for the trace and
$\lambda_{\max}(\Lambda)$ for the largest eigenvalue, one has

$$
\mathbb E\|M\|_{2\to 1}
\le 2\sqrt{k\operatorname{Tr}(\Lambda)}+k\sqrt{\lambda_{\max}(\Lambda)}.
$$

## Depends on

- [Mean Vector](../../../../../Probability/moments/variances-and-covariances/covariance-matrices/mean-vector.md)
- [Covariance matrix of a random vector](../../../../../Probability/moments/variances-and-covariances/covariance-matrices/cov-matrix.md)

## Proof depends on

- [Uniform deviation of absolute projections](absolute-projection-deviation.md)
- [Variance of a linear combination as a quadratic form](../../../../../Biology/statistical-genetics/ld-score-regression-and-summary-statistics/ld-score-regression/variance-fun-sum-mul-eq.md)

## Sources

- Y. Cherapanamjeri, N. Flammarion and P. L. Bartlett, [*Fast mean estimation with sub-Gaussian rates*](https://proceedings.mlr.press/v99/cherapanamjeri19b/cherapanamjeri19b.pdf), COLT 2019, PMLR 99, Appendix B, Definition 14 for the norm and Lemma 17 with its proof for the estimate, PDF pp. 14–16.
- S. B. Hopkins, *Mean estimation with sub-Gaussian rates in polynomial time*, [arXiv:1809.07425v4](https://arxiv.org/abs/1809.07425v4) (2019), Definition 2.9, p. 16, Lemma 2.12, p. 17, and its proof in Appendix A, pp. 30–31, for the same norm and bound with the largest eigenvalue.
