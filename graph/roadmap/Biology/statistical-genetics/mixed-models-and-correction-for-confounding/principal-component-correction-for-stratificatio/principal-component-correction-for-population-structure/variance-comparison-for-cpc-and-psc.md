# Variance comparison for CPC and PSC

Let $Y=X\beta+\varepsilon$ on a probability space, with fixed $X\in\mathbb R^{n\times p}$, $p\ge 1$, fixed $\beta\in\mathbb R^p$ and $\varepsilon\sim N(0,\sigma^2 I_n)$ for $\sigma\in\mathbb R$. Each column of $X$ has sum zero and Euclidean norm one. Let $x=X_{\cdot 1}$ denote the tested variant and let $X_{(-1)}$ omit this column.

Take compact singular value decompositions of $X_{(-1)}$ and $X$, with matrices of left singular vectors $U$ and $\bar U$ respectively, in nonincreasing order of positive singular values. Fix any choices of orthonormal singular vectors in the event of ties. For the same integer $k$ between zero and the smaller rank, let $A=U_{1:k}$ and $\bar A=\bar U_{1:k}$ denote the first $k$ columns. Assume

$$x^\top(I-AA^\top)x>0,\qquad x^\top(I-\bar A\bar A^\top)x>0.$$

Let $\hat\alpha$ (CPC) and $\hat{\bar\alpha}$ (PSC) be the coefficients of $x$ in the least-squares fits of $Y$ on $[x,A]$ and $[x,\bar A]$, respectively, without an intercept. When $k=0$ both fits use only $x$.

**Theorem (variance comparison).** $\mathrm{Var}(\hat\alpha) \le \mathrm{Var}(\hat{\bar\alpha})$: removing the tested variant before computing principal components never increases the variance.

## Depends on

- [Multivariate normal distribution](../../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/multivariate-gaussian.md)
- [Ordinary least-squares estimator](../../../../../Probability/linear-models-multivariate/ordinary-least-squares/sampling-properties-of-the-ordinary-least-square/ols-estimator.md)

## Proof depends on

- [Bias and variance of corrected population correction (CPC) with distinct positive singular values](bias-and-variance-of-cpc.md)
- [Bias and variance of population structure correction (PSC) in GWAS](bias-and-variance-of-psc.md)
- [Frisch–Waugh–Lovell theorem, existence](../exists-frisch-waugh-lovell.md)
- [Frisch–Waugh–Lovell theorem, uniqueness](../frisch-waugh-lovell.md)
- [Covariance of a linear estimator in the linear model](../../../../../Probability/linear-models-multivariate/ordinary-least-squares/gauss-markov-the-blue-covariance-ordering-in-the/covariance-mul-vec-apply.md)
- [Ky Fan's trace maximum principle](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/ky-fan-s-trace-maximum-principle/is-greatest-trace.md)

## Sources

- The Tien Mai and Pierre Alquier, “Understanding the Population Structure Correction Regression”, *Proceedings of the 4th International Conference on Statistics: Theory and Applications (ICSTA 2022)*, Avestia Publishing (2022), paper 114, DOI 10.11159/icsta22.114 (not read; unverified).
- The Tien Mai and Pierre Alquier, *Understanding the population structure correction regression*, [arXiv:2108.05655v1](https://arxiv.org/abs/2108.05655v1) (2021), Section 2, Theorems 1–3 and Appendix A.3, p. 15.
