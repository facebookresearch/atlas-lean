# Approximate factor structure and APT

On a large asset market, returns have an approximate K-factor structure exactly when only K eigenvalues of the return covariance matrices can grow without bound; the loadings are then recovered from principal components along subsequences, and no asymptotic arbitrage yields approximate K-factor pricing.

**Setting.** Assets $i=1,2,\dots$ have returns in $L^2(P)$ with means $\mu_i$; $\Sigma_n$ is the covariance matrix of the first $n$ returns, with eigenvalues $\lambda_1(\Sigma_n)\ge\dots\ge\lambda_n(\Sigma_n)$. Returns have an approximate $K$-factor structure (see [Linear factor model of asset returns](linear-factor-model-of-returns.md)) if $\Sigma_n=B_nB_n^\top+R_n$ for nested $n\times K$ loading matrices $B_n$ with rows $b_i^\top$ and positive semidefinite $R_n$ with $\sup_n\lambda_1(R_n)<\infty$. Asymptotic arbitrage is defined as in [Arbitrage pricing theory: bounded sum of squared pricing errors](huberman-apt-pricing-error-bound.md).

**Theorem (Chamberlain and Rothschild 1983).** (i) Returns have an approximate $K$-factor structure if and only if $\sup_n\lambda_{K+1}(\Sigma_n)<\infty$. If moreover $\lambda_K(\Sigma_n)\to\infty$, the loadings may be taken as simultaneous rowwise subsequential limits of the $K$ leading eigenvectors of $\Sigma_n$ scaled by the square roots of their eigenvalues. (ii) Under an approximate $K$-factor structure and no asymptotic arbitrage there are $\rho_0\in\mathbb{R}$ and $\rho\in\mathbb{R}^K$ with

$$
\sum_{i=1}^\infty\big(\mu_i-\rho_0-b_i^\top\rho\big)^2<\infty.
$$

## Expansion

- Necessity in (i) follows from Weyl's inequality $\lambda_{K+1}(\Sigma_n)\le\lambda_1(R_n)$; sufficiency splits $\Sigma_n$ into its leading $K$-dimensional spectral part and a remainder, with a diagonal argument over nested $n$ that extracts simultaneous rowwise subsequential limits of the loadings.
- Work in the Hilbert space of portfolio payoffs: on the zero-budget factor-neutral portfolios, no asymptotic arbitrage makes the expected-return functional continuous with respect to the idiosyncratic covariance seminorm.
- Project the mean vector onto the span of $\mathbf{1}$ and the loading columns; the bounded largest eigenvalue of $R_n$ turns the continuity bound into a finite sum of squared residuals.

## Depends on

- [Linear factor model of asset returns](linear-factor-model-of-returns.md)
- [Arbitrage pricing theory: bounded sum of squared pricing errors](huberman-apt-pricing-error-bound.md)

## Proof depends on

- [Arbitrage pricing theory: bounded sum of squared pricing errors](huberman-apt-pricing-error-bound.md)
- [Mean-variance frontier portfolio](mean-variance-frontier-portfolio.md)

## Sources

- [Chamberlain and Rothschild, Arbitrage, factor structure, and mean-variance analysis on large asset markets (1983)](https://doi.org/10.2307/1912275)
