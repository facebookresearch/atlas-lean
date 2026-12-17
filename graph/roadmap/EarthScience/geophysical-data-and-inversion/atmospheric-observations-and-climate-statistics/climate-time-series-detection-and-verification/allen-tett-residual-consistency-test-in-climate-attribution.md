# Allen–Tett residual consistency test with an independent control covariance: exact scaled-F law

In optimal fingerprinting on $\kappa$ EOFs with $m$ patterns, fitted with the known noise covariance and tested against an independent control estimate $\hat C_2$ from $\nu \ge \kappa$ segments, the residual statistic $\hat e^\top \hat C_2^{-1}\hat e/(\kappa - m)$ has the exact law $\frac{\nu}{\nu - \kappa + 1}F_{\kappa - m,\,\nu - \kappa + 1}$.

**Setting.** Work in the space of the leading $\kappa$ [area-weighted EOFs](area-weighted-spherical-empirical-orthogonal-functions.md) of control variability: $y \in \mathbb{R}^\kappa$, a matrix of response patterns $X \in \mathbb{R}^{\kappa \times m}$ of full column rank with $1 \le m < \kappa$, and $y = X\beta + \varepsilon$ with $\varepsilon \sim \mathcal{N}(0, C_N)$, $C_N$ symmetric positive definite. Let $\hat\beta = (X^\top C_N^{-1} X)^{-1} X^\top C_N^{-1} y$ be the [generalized least-squares estimate](../../../../Probability/linear-models-multivariate/generalized-least-squares/gls-estimator.md) computed with $C_N$ (the optimal fingerprinting estimate), let $\hat e = y - X\hat\beta$, and write $d = \kappa - m \ge 1$. Independently of $y$, let $z_1, \dots, z_\nu$ be independent $\mathcal{N}(0, C_N)$ control segments with $\nu \ge \kappa$, and $\hat C_2 = \frac{1}{\nu}\sum_{l=1}^{\nu} z_l z_l^\top$, so that $\nu\hat C_2$ is Wishart $W_\kappa(\nu, C_N)$ and invertible almost surely.

**Known-covariance prerequisite.** With $C_N$ itself, $r^2 = \hat e^\top C_N^{-1}\hat e = \min_{u \in \operatorname{col} X} (y - u)^\top C_N^{-1}(y - u)$, the minimum being attained at the generalized least-squares fit. Because $y - u$ ranges over $\varepsilon - \operatorname{col} X$, this is the Gaussian projection statistic of $\varepsilon$ for the subspace $\operatorname{col} X$ of codimension $d$; by the [chi-square law of the Gaussian projection statistic](../../../../Probability/linear-models-multivariate/chi-square-law-of-gaussian-projection-residuals/map-gauss-proj-stat-multivariate-gaussia.md), $r^2 \sim \chi^2_d$ for every $\beta$.

**Theorem.** Under the model, for every $\beta$, with $\nu' = \nu - \kappa + 1 \ge 1$,

$$
\frac{\hat e^\top \hat C_2^{-1} \hat e}{d} \ \sim\ \frac{\nu}{\nu'}\,F_{d,\,\nu'} .
$$

**Proof.** The residual $\hat e$ is nonzero almost surely, since its whitened form is a standard Gaussian vector projected onto a subspace of dimension $d \ge 1$. Write $\hat e^\top \hat C_2^{-1}\hat e = \nu\, r^2 / Q$ with

$$
Q = \frac{\hat e^\top C_N^{-1} \hat e}{\hat e^\top (\nu\hat C_2)^{-1} \hat e} .
$$

For a Wishart matrix $A \sim W_\kappa(\nu, C_N)$ with $\nu \ge \kappa$ and any random vector $Y$ independent of $A$ with $P(Y = 0) = 0$, the ratio $Y^\top C_N^{-1} Y / Y^\top A^{-1} Y$ is $\chi^2_{\nu - \kappa + 1}$ and independent of $Y$ (Muirhead, Theorem 3.2.12). Taking $Y = \hat e$ gives $Q \sim \chi^2_{\nu'}$ independent of $\hat e$, hence of $r^2 \sim \chi^2_d$. Therefore $\hat e^\top \hat C_2^{-1}\hat e/d = (\nu/\nu')\,(r^2/d)/(Q/\nu')$, and the last ratio is $F_{d, \nu'}$ by definition.

**Use and limits.** Allen and Tett proposed the residual consistency check: a residual much larger than internal variability predicts, judged in the upper tail of the reference law, signals that the model's variability or response patterns are inconsistent with the observations. A large residual is compatible with several failures (underestimated variability, missing or misshaped forcing patterns, a truncation $\kappa$ that is too large) and does not diagnose which one; a lower-tail check for overestimated variability is a separate diagnostic. The exact law above assumes the fit uses the true $C_N$ and the test uses an independent control sample. It is far from the naive $F_{d,\nu}$ for small $\nu$: with $\nu = \kappa = 3$ and $m = 2$ it is $3F_{1,1}$, which has no finite mean. If $\hat\beta$ is fitted with an estimated covariance, a different calibration is needed. With $m = \kappa$ the residual vanishes identically and no test is possible.

## Depends on

- [Area-weighted spherical Empirical Orthogonal Functions (EOFs)](area-weighted-spherical-empirical-orthogonal-functions.md)
- [Generalized least-squares estimator](../../../../Probability/linear-models-multivariate/generalized-least-squares/gls-estimator.md)
- [Chi-square law of the Gaussian projection statistic](../../../../Probability/linear-models-multivariate/chi-square-law-of-gaussian-projection-residuals/map-gauss-proj-stat-multivariate-gaussia.md)

## Proof depends on

- [Generalized least-squares estimator](../../../../Probability/linear-models-multivariate/generalized-least-squares/gls-estimator.md)
- [Chi-square law of the Gaussian projection statistic](../../../../Probability/linear-models-multivariate/chi-square-law-of-gaussian-projection-residuals/map-gauss-proj-stat-multivariate-gaussia.md)

## Sources

- M. R. Allen and S. F. B. Tett, Checking for model consistency in optimal fingerprinting, Clim. Dyn. 15 (1999), 419–434, [DOI:10.1007/s003820050291](https://doi.org/10.1007/s003820050291) (the residual consistency check)
- R. J. Muirhead, Aspects of Multivariate Statistical Theory, Wiley (1982), Theorem 3.2.12, [DOI:10.1002/9780470316559](https://doi.org/10.1002/9780470316559) (the Wishart ratio law)
- A. Ribes, S. Planton, and L. Terray, Application of regularised optimal fingerprinting to attribution. Part I: method, properties and idealised analysis, Clim. Dyn. 41 (2013), 2817–2836, [DOI:10.1007/s00382-013-1735-7](https://doi.org/10.1007/s00382-013-1735-7)
