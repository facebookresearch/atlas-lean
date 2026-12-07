# Exact BLMM Bayes factor for known variances

This page concerns the Bayesian linear mixed model (BLMM) for SNP association when its variance components $\lambda$ and $\tau$ are known instead of being given a prior. It asks how the null-based Bayes factor of a candidate prior covariance $W$ for the SNP effects can be computed in closed form.

**Model.** For $n$ individuals, a quantitative trait $\mathbf{y}$ follows the linear mixed model

$$
\mathbf{y} = X\mathbf{a} + G\mathbf{b} + \mathbf{u} + \mathbf{e}, \qquad \mathbf{e} \sim \mathrm{N}(\mathbf{0}, \tau^{-1} I), \qquad \mathbf{u} \sim \mathrm{N}(\mathbf{0}, \lambda\tau^{-1} K),
$$

where $X$ holds controlled covariates (intercept, age, sex), $G$ the genotypes of $p$ candidate SNPs with effects $\mathbf{b}$, and $\mathbf{u}$ a random effect with known kinship or population-structure matrix $K$. The Bayesian version (BLMM) puts flat priors on $\mathbf{a}$ (the limit $\Psi^{-1} \to 0$ of $\mathbf{a} \sim \mathrm{N}(\mathbf{0}, \Psi)$, with $\Psi$ diagonal) and a prior $\mathbf{b} \sim \mathrm{N}(\mathbf{0}, W)$ whose covariance $W$ defines the candidate model. The choice $W = 0$ is the null model $\mathbf{b} \equiv \mathbf{0}$. On this page $\lambda$ and $\tau$ are fixed known values. The null-based Bayes factor is

$$
\mathrm{BF}(W) = \lim_{\Psi^{-1}\to 0}\frac{P(\mathbf{y}\mid X, G, K, W)}{P(\mathbf{y}\mid X, G, K, W = 0)} .
$$

**Generalized least squares.** Write $\Sigma = I + \lambda K$, so that $\mathbf{u} + \mathbf{e} \sim \mathrm{N}(\mathbf{0}, \tau^{-1}\Sigma)$. The generalized least squares estimates of $(\mathbf{a}, \mathbf{b})$ are

$$
\begin{pmatrix}\hat{\mathbf{a}} \\ \hat{\mathbf{b}}\end{pmatrix} = \big[(X\ G)^\top\Sigma^{-1}(X\ G)\big]^{-1}(X\ G)^\top\Sigma^{-1}\mathbf{y},
$$

and $\hat V = \operatorname{Var}(\hat{\mathbf{b}}) = \tau^{-1}\big[G^\top\Sigma^{-1}G - G^\top\Sigma^{-1}X(X^\top\Sigma^{-1}X)^{-1}X^\top\Sigma^{-1}G\big]^{-1}$ is the $p \times p$ variance of $\hat{\mathbf{b}}$. In the formula below, $I$ is the $p \times p$ identity matrix and $\lvert\cdot\rvert$ the determinant.

**Lemma.** If $\lambda$ and $\tau$ are known, then with $\hat{\mathbf{b}}$ the generalized least squares estimate of $\mathbf{b}$ and $\hat V = \operatorname{Var}(\hat{\mathbf{b}})$,

$$
\mathrm{BF}(W) = \big|I + \hat V^{-1} W\big|^{-1/2}\exp\Big(\tfrac12\,\hat{\mathbf{b}}^\top \hat V^{-1}\big[W(I + \hat V^{-1}W)^{-1}\big]\hat V^{-1}\hat{\mathbf{b}}\Big).
$$

## Depends on

- [Generalized least-squares matrix](../../../../../../Probability/linear-models-multivariate/generalized-least-squares/gls-matrix.md)
- [Variance components of the linear mixed model](../../../../mixed-models-and-correction-for-confounding/bolt-lmm-mixed-model-association/model.md)

## Proof depends on

- [Generalized least-squares matrix](../../../../../../Probability/linear-models-multivariate/generalized-least-squares/gls-matrix.md)

## Expansion

With the variance components fixed, the model is Gaussian and conjugate. Integrating out $\mathbf{u}$ and the flat-prior $\mathbf{a}$ leaves a Gaussian likelihood for $\mathbf{b}$ centred at the GLS estimate $\hat{\mathbf{b}}$ with covariance $\hat V$. Integrating against $\mathrm{N}(\mathbf{0}, W)$ and dividing by the null gives the exact formula.

## Sources

- Xiaoquan Wen, "Bayesian model comparison in genetic association analysis: linear mixed modeling and SNP set testing", *Biostatistics* 16 (2015), 701–712, <https://doi.org/10.1093/biostatistics/kxv009>; preprint arXiv:1404.7197 (2014), Appendix A.1 (Lemma 1), <https://doi.org/10.48550/arXiv.1404.7197>.
