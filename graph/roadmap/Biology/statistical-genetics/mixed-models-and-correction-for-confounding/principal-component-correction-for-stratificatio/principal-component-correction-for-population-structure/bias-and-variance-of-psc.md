# Bias and variance of population structure correction (PSC) in GWAS

Let $X\in\mathbb R^{n\times p}$ be a fixed genotype matrix with $p\ge 1$ columns of sum zero and Euclidean norm one. For fixed $\beta\in\mathbb R^p$ and $\sigma\in\mathbb R$, let $Y=X\beta+\varepsilon$ with $\varepsilon\sim N(0,\sigma^2 I_n)$. The target is the effect $\beta_1$ of the tested variant $X_{\cdot 1}$. Write $X_{(-1)}$ and $\beta_{(-1)}$ for the matrix and coefficient vector with this variant removed.

Take any compact singular value decomposition $X=\bar U\bar\Sigma\bar V^{\top}$ of the **full** matrix, of rank $\bar r$. The columns of $\bar U$ and $\bar V$ are orthonormal and the positive singular values are in nonincreasing order. Define $\bar\gamma=\bar\Sigma\bar V^{\top}\beta$ using all of $\beta$, including $\beta_1$.

For an integer $0\le k\le\bar r$, let $\bar U_{1:k}$ consist of the first $k$ columns of $\bar U$ and let $\bar P=\bar U_{1:k}\bar U_{1:k}^{\top}$. Assume $\bar D=X_{\cdot 1}^{\top}(I-\bar P)X_{\cdot 1}>0$. The PSC estimator $\hat{\bar\alpha}$ is the coefficient of $X_{\cdot 1}$ in the least-squares fit of $Y$ on $[X_{\cdot 1},\bar U_{1:k}]$ without an intercept. For $k=0$ the fit uses only the tested variant. For $k=\bar r$ the non-collinearity condition cannot hold.

**Theorem (PSC).** The PSC estimator satisfies

$$\mathrm{bias}(\hat{\bar\alpha}) = \frac{X_{\cdot 1}^{\top}\big(\bar U_{(k+1):\bar r}\,\bar\gamma_{(k+1):\bar r} - X_{\cdot 1}\beta_1\big) + \beta_1\|X_{\cdot 1}^{\top}\bar U_{1:k}\|^2}{X_{\cdot 1}^{\top}X_{\cdot 1} - \|X_{\cdot 1}^{\top}\bar U_{1:k}\|^2} = \frac{X_{\cdot 1}^{\top}(I - \bar P)X_{(-1)}\beta_{(-1)}}{\bar D}, \qquad \mathrm{Var}(\hat{\bar\alpha}) = \frac{\sigma^2}{X_{\cdot 1}^{\top}X_{\cdot 1} - \|X_{\cdot 1}^{\top}\bar U_{1:k}\|^2}.$$

Here $\mathrm{bias}(\hat{\bar\alpha})=\mathbb E[\hat{\bar\alpha}]-\beta_1$, and the range $(k+1):\bar r$ selects the omitted columns and coordinates.

## Depends on

- [Multivariate normal distribution](../../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/multivariate-gaussian.md)
- [Ordinary least-squares estimator](../../../../../Probability/linear-models-multivariate/ordinary-least-squares/sampling-properties-of-the-ordinary-least-square/ols-estimator.md)
- [Bias of an estimator](../../../../../Probability/statistical-estimation/bias-and-mean-squared-error-of-estimators/bias.md)

## Proof depends on

- [Frisch–Waugh–Lovell theorem, existence](../exists-frisch-waugh-lovell.md)
- [Frisch–Waugh–Lovell theorem, uniqueness](../frisch-waugh-lovell.md)
- [Covariance of a linear estimator in the linear model](../../../../../Probability/linear-models-multivariate/ordinary-least-squares/gauss-markov-the-blue-covariance-ordering-in-the/covariance-mul-vec-apply.md)

## Sources

- The Tien Mai and Pierre Alquier, “Understanding the Population Structure Correction Regression”, *Proceedings of the 4th International Conference on Statistics: Theory and Applications (ICSTA 2022)*, Avestia Publishing (2022), paper 114, DOI 10.11159/icsta22.114 (not read; unverified).
- The Tien Mai and Pierre Alquier, *Understanding the population structure correction regression*, [arXiv:2108.05655v1](https://arxiv.org/abs/2108.05655v1) (2021), Section 2, §3.2 and Appendix A.2 (proof of Theorem 2), p. 15 (PSC bias and variance).
