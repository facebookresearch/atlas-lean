# Approximate BLMM Bayes factor with O(1/n) error

This page concerns the Bayesian linear mixed model (BLMM) for SNP association when the variance components $\lambda$ and $\tau$ are unknown and carry a prior. It asks how closely an analytic Bayes factor, which plugs in a family of estimators of $(\lambda, \tau)$ indexed by $\kappa \in [0,1]$, approximates the exact null-based Bayes factor.

**Model.** For $n$ individuals, a quantitative trait $\mathbf{y}$ follows the linear mixed model

$$
\mathbf{y} = X\mathbf{a} + G\mathbf{b} + \mathbf{u} + \mathbf{e}, \qquad \mathbf{e} \sim \mathrm{N}(\mathbf{0}, \tau^{-1} I), \qquad \mathbf{u} \sim \mathrm{N}(\mathbf{0}, \lambda\tau^{-1} K),
$$

where $X$ holds controlled covariates (intercept, age, sex), $G$ the genotypes of $p$ candidate SNPs with effects $\mathbf{b}$, and $\mathbf{u}$ a random effect with known kinship or population-structure matrix $K$. The Bayesian version (BLMM) puts flat priors on $\mathbf{a}$ (the limit $\Psi^{-1} \to 0$ of $\mathbf{a} \sim \mathrm{N}(\mathbf{0}, \Psi)$, with $\Psi$ diagonal), a prior $\mathbf{b} \sim \mathrm{N}(\mathbf{0}, W)$ whose covariance $W$ defines the candidate model, and any proper prior on $(\lambda, \tau)$. The covariance $W = W(\lambda, \tau)$ may depend on the variance components, for example $W = \tau^{-1}\Phi$ for a prior $\sqrt{\tau}\,\mathbf{b} \sim \mathrm{N}(\mathbf{0}, \Phi)$ on the standardized effect. The choice $W = 0$ is the null model $\mathbf{b} \equiv \mathbf{0}$. The null-based Bayes factor is

$$
\mathrm{BF}(W) = \lim_{\Psi^{-1}\to 0}\frac{P(\mathbf{y}\mid X, G, K, W)}{P(\mathbf{y}\mid X, G, K, W = 0)} .
$$

**Estimators.** Write $\Sigma(\lambda) = I + \lambda K$. For fixed $\lambda$ let $\tilde{\mathbf{a}}(\lambda) = (X^\top\Sigma(\lambda)^{-1}X)^{-1}X^\top\Sigma(\lambda)^{-1}\mathbf{y}$ be the generalized least squares estimate of $\mathbf{a}$ in the null model $\mathbf{y} = X\mathbf{a} + \mathbf{u} + \mathbf{e}$, and

$$
\begin{pmatrix}\hat{\mathbf{a}}(\lambda) \\ \hat{\mathbf{b}}(\lambda)\end{pmatrix} = \big[(X\ G)^\top\Sigma(\lambda)^{-1}(X\ G)\big]^{-1}(X\ G)^\top\Sigma(\lambda)^{-1}\mathbf{y}
$$

the generalized least squares estimates in the full model, both with covariance $\Sigma(\lambda)$. Let $\hat V(\lambda, \tau) = \operatorname{Var}(\hat{\mathbf{b}}(\lambda)) = \tau^{-1}\big[G^\top\Sigma(\lambda)^{-1}G - G^\top\Sigma(\lambda)^{-1}X(X^\top\Sigma(\lambda)^{-1}X)^{-1}X^\top\Sigma(\lambda)^{-1}G\big]^{-1}$. With residuals $\tilde{\mathbf{r}}(\lambda) = \mathbf{y} - X\tilde{\mathbf{a}}(\lambda)$ and $\hat{\mathbf{r}}(\lambda) = \mathbf{y} - X\hat{\mathbf{a}}(\lambda) - G\hat{\mathbf{b}}(\lambda)$, define for $\kappa \in [0,1]$

$$
\hat\tau(\lambda; \kappa) = \frac{n}{(1-\kappa)\,\tilde{\mathbf{r}}(\lambda)^\top\Sigma(\lambda)^{-1}\tilde{\mathbf{r}}(\lambda) + \kappa\,\hat{\mathbf{r}}(\lambda)^\top\Sigma(\lambda)^{-1}\hat{\mathbf{r}}(\lambda)}, \qquad l(\lambda; \kappa) = \frac n2\log\hat\tau(\lambda; \kappa) - \frac12\log\lvert\Sigma(\lambda)\rvert ,
$$

and let $\check\lambda(\kappa) = \arg\max_\lambda l(\lambda; \kappa)$ and $\check\tau = \hat\tau(\check\lambda(\kappa); \kappa)$. For $\kappa = 0$ these are the null-model MLEs of $(\lambda, \tau)$, and for $\kappa = 1$ the full-model MLEs. Let $\check{\mathbf{b}} = \hat{\mathbf{b}}(\check\lambda)$, $\check V = \hat V(\check\lambda, \check\tau)$ and $\check W = W(\check\lambda, \check\tau)$. In the formulas below, $I$ is the $p \times p$ identity matrix and $\lvert\cdot\rvert$ the determinant.

**Proposition.** Under the BLMM,

$$
\mathrm{ABF}(W, \kappa) = \big|I + \check V^{-1}\check W\big|^{-1/2}\exp\Big(\tfrac12\,\check{\mathbf{b}}^\top\check V^{-1}\big[\check W(I + \check V^{-1}\check W)^{-1}\big]\check V^{-1}\check{\mathbf{b}}\Big)
$$

satisfies $\mathrm{BF}(W) = \mathrm{ABF}(W, \kappa)\,(1 + O(1/n))$ for every $\kappa \in [0,1]$. The bound is for this family of estimators; another plug-in between the null-model and full-model MLEs is not covered. The formula tolerates collinear genotypes and rank-deficient $W$. For a single SNP ($p = 1$), with the scalars $\check\omega = \check W$, $\check v = \check V$ and $\check\beta = \check{\mathbf{b}}$, it reduces to Wakefield's approximate Bayes factor

$$
\mathrm{ABF}(\omega, \kappa) = \sqrt{\frac{\check v}{\check v + \check\omega}}\,\exp\Big(\frac12\,\frac{\check\omega}{\check v + \check\omega}\,\frac{\check\beta^2}{\check v}\Big).
$$

## Depends on

- [Exact BLMM Bayes factor for known variances](exact-blmm-bayes-factor-for-known-variances.md)
- [Wakefield's approximate Bayes factor](../../../../bayesian-fine-mapping-and-colocalization/wakefield-abf.md)
- [Generalized least-squares matrix](../../../../../../Probability/linear-models-multivariate/generalized-least-squares/gls-matrix.md)
- [Variance components of the linear mixed model](../../../../mixed-models-and-correction-for-confounding/bolt-lmm-mixed-model-association/model.md)

## Proof depends on

- [Exact BLMM Bayes factor for known variances](exact-blmm-bayes-factor-for-known-variances.md)
- [Generalized least-squares matrix](../../../../../../Probability/linear-models-multivariate/generalized-least-squares/gls-matrix.md)
- [Variance components of the linear mixed model](../../../../mixed-models-and-correction-for-confounding/bolt-lmm-mixed-model-association/model.md)

## Expansion

With unknown $(\lambda, \tau)$, a Laplace approximation of the integral over the variance components at $(\check\lambda(\kappa), \check\tau)$ gives a relative error $O(1/n)$. The $\kappa$-weighted split of the residual sums of squares in $\hat\tau(\lambda; \kappa)$ makes $\check\lambda(\kappa)$ a Laplace point shared by the numerator and denominator marginal likelihoods, so that their leading Laplace terms cancel in the ratio. As the prior becomes diffuse, $\log\mathrm{ABF}$ is driven by the Wald statistic $\check{\mathbf{b}}^\top\check V^{-1}\check{\mathbf{b}}$, and under small effects it connects to the variance component score statistic used in SNP-set tests, linking Bayesian model comparison to frequentist LMM association tests. Averaging over a grid of $W$ (effect-size scales and burden versus variance-component structures) gives robust SNP-set tests.

## Sources

- Xiaoquan Wen, "Bayesian model comparison in genetic association analysis: linear mixed modeling and SNP set testing", *Biostatistics* 16 (2015), 701–712, <https://doi.org/10.1093/biostatistics/kxv009>; preprint arXiv:1404.7197 (2014), Section 3 (Proposition 1 and Remarks 1–2), <https://doi.org/10.48550/arXiv.1404.7197>.
- J. Wakefield, "Bayes factors for genome-wide association studies: comparison with P-values", Genetic Epidemiology 33 (2009), 79–86, <https://doi.org/10.1002/gepi.20359>.
