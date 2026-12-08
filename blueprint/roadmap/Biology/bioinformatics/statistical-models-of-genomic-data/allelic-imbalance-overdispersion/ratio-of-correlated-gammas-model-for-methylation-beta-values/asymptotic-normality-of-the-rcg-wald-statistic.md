# Asymptotic normality of the RCG Wald statistic

This page is about testing, at one CpG site, whether one covariate is associated with methylation in the ratio-of-correlated-gammas regression model. It asks how the Wald statistic for one coefficient of the contrast vector behaves, as the sample size grows, when that coefficient is zero.

Let $(b_i, X_i)$, $i = 1,\dots,n$, be independent observations at one CpG site that follow the [Ratio-of-correlated-gammas regression model](ratio-of-correlated-gammas-regression-model.md). Here $b_i \in (0,1)$ is the beta value and $X_i = (1, X_{i1},\dots,X_{ip})^{\top}$ is the covariate vector. The parameter $\alpha > 0$ is the common gamma shape of the methylated and unmethylated intensities $M$ and $U$, and $\rho \in (0,1)$ is their correlation. The vector $\gamma = \zeta_m - \zeta_u = (\gamma_0,\dots,\gamma_p)^{\top} \in \mathbb{R}^{p+1}$ is the contrast of the coefficient vectors of the log-linear rates $\log \lambda_m = X^{\top}\zeta_m$ and $\log \lambda_u = X^{\top}\zeta_u$, so the mean ratio is $\theta \mid X = \mathrm{E}(U\mid X)/\mathrm{E}(M\mid X) = \exp(X^{\top}\gamma)$. The log-likelihood is

$$\ell(\alpha,\rho,\gamma) = \sum_{i=1}^n \Bigl[\log\Gamma(2\alpha) - 2\log\Gamma(\alpha) + \alpha X_i^{\top}\gamma + \alpha\log(1-\rho) + \log\bigl((e^{X_i^{\top}\gamma}-1)b_i + 1\bigr) + (\alpha-1)\log\bigl(b_i(1-b_i)\bigr) - \bigl(\alpha+\tfrac12\bigr)\log\Bigl(\bigl((e^{X_i^{\top}\gamma}-1)b_i+1\bigr)^2 - 4\rho\, e^{X_i^{\top}\gamma} b_i(1-b_i)\Bigr)\Bigr],$$

where $\Gamma$ is the gamma function. The maximum-likelihood estimates $(\hat\alpha,\hat\rho,\hat\gamma)$ maximize $\ell$ jointly over $\alpha$, $\rho$ and $\gamma$. For $k \in \{1,\dots,p\}$, $\gamma_k$ is the coefficient of the $k$-th covariate $X_k$, $\hat\gamma_k$ is its estimate, and $(J^{-1})_{kk}$ is the $k$-th diagonal entry of the inverse of the matrix $J$. $H_0: \gamma_k = 0$ is the null hypothesis that this coefficient is zero.

**Theorem.** For maximum-likelihood estimates $(\hat\alpha,\hat\rho,\hat\gamma)$ and observed information $J = -\partial^2\ell/\partial\gamma\,\partial\gamma^{\top}$ evaluated there, the Wald statistic
$$Z_k = \frac{\hat\gamma_k}{\sqrt{(J^{-1})_{kk}}}$$
is asymptotically standard normal under $H_0: \gamma_k = 0$ as $n \to \infty$, under the usual regularity conditions for maximum likelihood.

## Depends on

- [Ratio-of-correlated-gammas regression model](ratio-of-correlated-gammas-regression-model.md)

## Proof depends on

- [Ratio-of-correlated-gammas regression model](ratio-of-correlated-gammas-regression-model.md)

## Expansion

The authors maximize $\ell$ jointly over $\gamma$, $\alpha$ and $\rho$ by gradient boosting with linear base learners. The Wald test is then the standard asymptotic one.

## Sources

- L. Weinhold, S. Wahl, S. Pechlivanis, P. Hoffmann and M. Schmid, "A statistical model for the analysis of beta values in DNA methylation studies", BMC Bioinformatics 17 (2016), 480, <https://doi.org/10.1186/s12859-016-1347-4>, PMCID PMC5120494. Section "Estimation and hypothesis tests", Eq. (14); see also the Introduction.
