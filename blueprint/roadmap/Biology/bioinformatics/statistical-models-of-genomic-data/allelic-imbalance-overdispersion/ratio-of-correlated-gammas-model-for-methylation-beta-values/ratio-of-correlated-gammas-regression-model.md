# Ratio-of-correlated-gammas regression model

This page is about a regression model for DNA methylation beta values at one CpG site. In it, the methylated and unmethylated signal intensities are correlated gamma variables with log-linear rates. It asks which function of the coefficients the likelihood depends on, and what a zero coefficient means for a covariate.

Let $M$ and $U$ be the methylated and unmethylated signal intensities at a CpG site, with beta value $b = M/(M+U)$. Under the Wicksell–Kibble bivariate gamma distribution, $M$ and $U$ are gamma distributed with common shape $\alpha > 0$ and rates $\lambda_m, \lambda_u > 0$, so their means are $\alpha/\lambda_m$ and $\alpha/\lambda_u$, and their Pearson correlation is $\rho \in (0,1)$. The [beta-value density under the Wicksell–Kibble bivariate gamma](beta-value-density-under-the-wicksell-kibble-bivariate-gamma.md) is the density of $b$ under this distribution.

Let $(b_i, X_i)$, $i = 1,\dots,n$, be independent observations at one CpG site, with beta value $b_i \in (0,1)$ and covariate vector $X_i = (1, X_{i1},\dots,X_{ip})^{\top}$. For $k \in \{1,\dots,p\}$, $X_k$ is the $k$-th covariate, and a vector in $\mathbb{R}^{p+1}$ has components indexed $0,\dots,p$ to match $X$. The ratio-of-correlated-gammas (RCG) model assumes that, given $X_i$, $b_i$ has the beta-value density under the Wicksell–Kibble bivariate gamma with common shape $\alpha$ and correlation $\rho$, and log-linear rates

$$\log \lambda_m = X^{\top}\zeta_m, \qquad \log \lambda_u = X^{\top}\zeta_u, \qquad \text{so} \quad \log \mathrm{E}(M\mid X) = \log\alpha - X^{\top}\zeta_m,\quad \log \mathrm{E}(U\mid X) = \log\alpha - X^{\top}\zeta_u ,$$

where $\zeta_m, \zeta_u \in \mathbb{R}^{p+1}$ are coefficient vectors and $\mathrm{E}(\cdot\mid X)$ is the conditional expectation given $X$. $\Gamma$ is the gamma function, and $\ell$ is the log-likelihood of the sample as a function of $\alpha$, $\rho$ and $\gamma$.

**Proposition.** With $\gamma = \zeta_m - \zeta_u \in \mathbb{R}^{p+1}$ the mean ratio is $\theta \mid X = \mathrm{E}(U\mid X)/\mathrm{E}(M\mid X) = \exp(X^{\top}\gamma)$, and the log-likelihood is
$$\ell(\alpha,\rho,\gamma) = \sum_{i=1}^n \Bigl[\log\Gamma(2\alpha) - 2\log\Gamma(\alpha) + \alpha X_i^{\top}\gamma + \alpha\log(1-\rho) + \log\bigl((e^{X_i^{\top}\gamma}-1)b_i + 1\bigr) + (\alpha-1)\log\bigl(b_i(1-b_i)\bigr) - \bigl(\alpha+\tfrac12\bigr)\log\Bigl(\bigl((e^{X_i^{\top}\gamma}-1)b_i+1\bigr)^2 - 4\rho\, e^{X_i^{\top}\gamma} b_i(1-b_i)\Bigr)\Bigr].$$
So the likelihood identifies only the contrast $\gamma$, not $\zeta_m$ and $\zeta_u$ separately. A covariate $X_k$ is unassociated with methylation exactly when it multiplies $\mathrm{E}(M\mid X)$ and $\mathrm{E}(U\mid X)$ by the same factor, that is when $\gamma_k = 0$.

## Depends on

- [Beta-value density under the Wicksell–Kibble bivariate gamma](beta-value-density-under-the-wicksell-kibble-bivariate-gamma.md)

## Proof depends on

- [Beta-value density under the Wicksell–Kibble bivariate gamma](beta-value-density-under-the-wicksell-kibble-bivariate-gamma.md)

## Expansion

Substituting $\theta_i = \exp(X_i^{\top}\gamma)$ into the $\theta$-form of the beta-value density and summing logarithms gives $\ell$. Since $\theta$ is a ratio of the two means, any common shift of $\zeta_m$ and $\zeta_u$ cancels, which is why only $\gamma$ enters. Unlike beta regression, where $M$ and $U$ are independent with a common rate, the parameter $\rho$ absorbs the positive correlation between the two channels that arrays show at most sites.

## Sources

- L. Weinhold, S. Wahl, S. Pechlivanis, P. Hoffmann and M. Schmid, "A statistical model for the analysis of beta values in DNA methylation studies", BMC Bioinformatics 17 (2016), 480, <https://doi.org/10.1186/s12859-016-1347-4>, PMCID PMC5120494. Section "A statistical model for the ratio of correlated gamma distributed random variables", Eqs. (11)–(13) and the paragraph after Eq. (13).
