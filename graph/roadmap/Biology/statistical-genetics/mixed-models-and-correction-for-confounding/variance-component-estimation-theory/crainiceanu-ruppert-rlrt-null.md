# Crainiceanu-Ruppert exact null law of the restricted likelihood ratio test

In a linear mixed model with one variance component, the restricted likelihood ratio test of zero variance has an exact finite-sample null law built from weighted chi-square variables, whose point mass at zero can far exceed one half.

Let $y=X\beta+Zb+\varepsilon$ with $X$ an $n\times p$ matrix of rank $p<n$, independent $b\sim N(0,\sigma_b^2\Sigma)$ and $\varepsilon\sim N(0,\sigma_\varepsilon^2I_n)$, $\sigma_\varepsilon^2>0$, $\Sigma$ positive definite, let $P_0=I-X(X^\top X)^{-1}X^\top$, let $\mu_1,\dots,\mu_K$ be the positive eigenvalues of $\Sigma^{1/2}Z^\top P_0Z\Sigma^{1/2}$, so that $K\le n-p$, and let $w_1,\dots,w_{n-p}$ be independent $N(0,1)$.

**Theorem (Crainiceanu and Ruppert, 2004).** Under the hypotheses above, under $H_0:\sigma_b^2=0$ the restricted likelihood ratio statistic has the exact law

$$
\mathrm{RLRT}_n\overset{d}{=}\sup_{\lambda\ge0}\Bigl[(n-p)\log\Bigl(1+\frac{N_n(\lambda)}{D_n(\lambda)}\Bigr)-\sum_{s=1}^{K}\log(1+\lambda\mu_s)\Bigr],
$$

with $N_n(\lambda)=\sum_{s=1}^{K}\frac{\lambda\mu_s}{1+\lambda\mu_s}w_s^2$ and $D_n(\lambda)=\sum_{s=1}^{K}\frac{w_s^2}{1+\lambda\mu_s}+\sum_{s=K+1}^{n-p}w_s^2$, which is positive almost surely.

## Depends on

None.

## Proof depends on

- [Closed form of the restricted log-likelihood](../../../../Probability/linear-models-multivariate/ordinary-least-squares/restricted-residual-maximum-likelihood-error-con/reml-log-lik-eq.md)
- [Wilks' theorem, supremum form](../../../../Probability/hypothesis-testing/score-wald-and-likelihood-ratio-tests/tendsto-in-distribution-two-mul-i-sup-lo.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Spectral representation of the restricted likelihood.
2. Representation of RLRT as a supremum over lambda.
3. Exact null law and point mass at zero.

## Sources

- [C. M. Crainiceanu and D. Ruppert, *Likelihood ratio tests in linear mixed models with one variance component*, Journal of the Royal Statistical Society Series B 66 (2004), 165-185](https://doi.org/10.1111/j.1467-9868.2004.00438.x)
