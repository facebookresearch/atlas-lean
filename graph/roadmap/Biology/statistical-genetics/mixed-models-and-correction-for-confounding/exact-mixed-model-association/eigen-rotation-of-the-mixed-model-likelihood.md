# Exact per-SNP mixed-model association by eigen-rotation of the relatedness matrix

Let $y \in \mathbb{R}^n$ be phenotypes, $W \in \mathbb{R}^{n \times c}$ covariates (including an intercept), $x \in \mathbb{R}^n$ the genotypes of the SNP under test, and $K$ a known symmetric positive semidefinite $n \times n$ relatedness matrix. The linear mixed model is

$$y = W\alpha + x\beta + u + \varepsilon, \qquad u \sim \mathcal{N}_n(0, \lambda\tau^{-1} K), \qquad \varepsilon \sim \mathcal{N}_n(0, \tau^{-1} I_n),$$

with $u$ and $\varepsilon$ independent, residual precision $\tau > 0$ and variance ratio $\lambda \ge 0$. Write the eigendecomposition $K = U D U^{\top}$ with $U$ orthogonal and $D = \operatorname{diag}(d_1, \dots, d_n)$, and put $\tilde y = U^{\top} y$, $\tilde W = U^{\top} W$, $\tilde x = U^{\top} x$.

**Proposition (rotation; Zhou and Stephens 2012).** The rotated data satisfy $\tilde y = \tilde W\alpha + \tilde x \beta + \tilde e$ with $\tilde e \sim \mathcal{N}_n\big(0, \tau^{-1}(\lambda D + I_n)\big)$, a diagonal covariance. Hence the log-likelihood is

$$\ell(\lambda, \alpha, \beta, \tau) = \frac n2 \log\frac{\tau}{2\pi} - \frac12 \sum_{i=1}^{n} \log(\lambda d_i + 1) - \frac\tau2 \sum_{i=1}^{n} \frac{(\tilde y_i - \tilde W_{i\cdot}\alpha - \tilde x_i\beta)^2}{\lambda d_i + 1}.$$

Assume $[W\ x]$ has full column rank and $y \notin \operatorname{col}[W\ x]$. For fixed $\lambda$, the maximizers $(\hat\alpha, \hat\beta)$ are the weighted least-squares estimates with weights $(\lambda d_i + 1)^{-1}$, and $\hat\tau^{-1} = \mathrm{RSS}_w(\lambda)/n$ is the weighted mean squared residual. The nondegeneracy condition is needed: since all weights are positive, $\mathrm{RSS}_w(\lambda) = 0$ for some (equivalently every) $\lambda$ exactly when $y \in \operatorname{col}[W\ x]$, and then $\ell \to \infty$ as $\tau \to \infty$, so no maximizer $\hat\tau$ exists.

## Depends on

- [Orthonormal error contrasts rotate to diagonalize a symmetric matrix](../../greml-and-haseman-elston-estimation-of-snp-herit/exists-is-spectral-contrast.md)
- [Generalized least-squares estimator](../bolt-lmm-mixed-model-association/gls.md)
- [Variance components of the linear mixed model](../bolt-lmm-mixed-model-association/model.md)

## Expansion

The marginal covariance of $y$ is $\tau^{-1}(\lambda K + I_n) = \tau^{-1} U(\lambda D + I_n)U^{\top}$, and an orthogonal change of coordinates preserves Gaussianity and the determinant up to the factor $\prod_i (\lambda d_i + 1)$, giving the displayed likelihood. Because the rotation $U$ depends only on $K$, not on the tested SNP or on $\lambda$, it is computed once; the per-SNP work reduces to rotating the new column $x$ and solving a diagonal-weighted least-squares problem for each trial $\lambda$. This is what makes exact per-SNP variance-component re-estimation, rather than fixing $\lambda$ at its null value as in approximate methods, affordable genome-wide.

## Remarks

The source's claims beyond the statement above. Zhou and Stephens (2012), Results: "involves only one eigen-decomposition of the relatedness matrix at the beginning (computational complexity $O(n^3)$). For each SNP tested, it effectively replaces the expensive additional eigen-decomposition step in EMMA with one matrix and vector multiplication (computational complexity $O(n^2)$). After this, like EMMA, each iteration of the following optimization step requires cheap operations (complexity $O(n)$) to evaluate both first and second derivatives of the target functions."

Zhou and Stephens (2012), Table 1 gives the time complexity of GEMMA as $O(mn^2 + cn^2 + pn^2 + pt_2c^2n)$, with footnote a: "Complexities are given assuming the usual genome-wide relatedness matrix, which has rank $n$. In the current implementation of various methods except EMMA, the first terms are actually $n^3$, but it would be straightforward to make them $mn^2$ in principle."

Zhou and Stephens (2012), Introduction: "Here, we present a new, more efficient, method for exact calculations that provides numerically identical results to EMMA (i.e. exact Wald or likelihood ratio test statistics)". The Introduction's "(effectively) exact" qualifies the statistics of the algorithm implemented in EMMA: "the most efficient algorithm for computing (effectively) exact association test statistics (either the Wald test or the likelihood ratio test), implemented in the Efficient Mixed Model Association (EMMA) software".

## Sources

- X. Zhou and M. Stephens, "Genome-wide efficient mixed-model analysis for association studies", Nature Genetics 44 (2012), 821–824, Introduction, Results and Table 1, <https://doi.org/10.1038/ng.2310> (PMC3386377).
