# Permuting y and V equals inverse-permuting X

This page is about permutations of the data in a linear mixed model for genome-wide association tests. It asks how permuting the phenotypes together with their covariance matrix relates to permuting the rows of the fixed-effects matrix. That joint permutation keeps the relatedness between individuals.

**Model.** For $n$ phenotypes $y\in\mathbb{R}^n$ and a fixed-effects matrix $X\in\mathbb{R}^{n\times c}$ (intercept, covariates and the SNP under test), the linear mixed model is

$$y = X\beta + u + \epsilon,\qquad u\sim N(0,\sigma_g^2 K),\qquad \epsilon\sim N(0,\sigma_e^2 I),$$

so $y\sim N(X\beta, V)$ with $V = \sigma_g^2K + \sigma_e^2I$ and $K$ a genetic similarity matrix. Here $\beta\in\mathbb{R}^c$ are the effect sizes of the fixed effects, $u\in\mathbb{R}^n$ are the random genetic effects, and $\epsilon\in\mathbb{R}^n$ are the residual effects. $\sigma_g^2$ and $\sigma_e^2$ are the genetic and residual variance components, and $I$ is the $n\times n$ identity matrix. The likelihood is the Gaussian density $N(y\mid X\beta, V)$. The generalized least-squares estimate of $\beta$ is $\hat\beta = (X^{\top}V^{-1}X)^{-1}X^{\top}V^{-1}y$. The test statistic is the F-test statistic for the null hypothesis that the SNP under test has no effect on the phenotype.

**Permutation matrix.** For a permutation $\tau$ of $\{1,\dots,n\}$, its permutation matrix $P_\tau$ is the $n\times n$ matrix whose $i$-th row is the $\tau(i)$-th row of $I$. So $(P_\tau y)_i = y_{\tau(i)}$, the matrix $P_\tau VP_\tau^{\top}$ has entries $V_{\tau(i)\tau(j)}$, and $P_\tau^{\top}$, the transpose of $P_\tau$, is the permutation matrix of the inverse permutation $\tau^{-1}$, with $P_\tau^{\top}P_\tau = I$.

**Lemma.** Let $\tau$ be a permutation of $\{1,\dots,n\}$ with permutation matrix $P_\tau$. Permuting the entries of $y$ and the rows and columns of $V$ by $\tau$ (that is, $y\mapsto P_\tau y$, $V\mapsto P_\tau VP_\tau^{\top}$) is equivalent to permuting the rows of $X$ by $\tau^{-1}$ ($X\mapsto P_\tau^{\top}X$) and leaving $y$ and $V$ unchanged: the likelihoods, the generalized least-squares estimates of $\beta$ and the test statistics coincide.

## Depends on

- [Variance components of the linear mixed model](../../mixed-models-and-correction-for-confounding/bolt-lmm-mixed-model-association/model.md)
- [Generalized least-squares estimator](../../mixed-models-and-correction-for-confounding/bolt-lmm-mixed-model-association/gls.md)

## Proof depends on

None.

## Expansion

With $V' = P_\tau VP_\tau^{\top}$, $V'^{-1} = P_\tau V^{-1}P_\tau^{\top}$ and $P_\tau^{\top}P_\tau = I$, the Gaussian log-likelihood satisfies $\log N(P_\tau y\mid X\beta, V') = \log N(y\mid P_\tau^{\top}X\beta, V)$. This holds because the quadratic form $(P_\tau y - X\beta)^{\top}V'^{-1}(P_\tau y - X\beta) = (y - P_\tau^{\top}X\beta)^{\top}V^{-1}(y - P_\tau^{\top}X\beta)$ and $\det V' = \det V$. The variance-component ratio and the eigen-rotated design still have to be recomputed for each permutation.

## Sources

- John M, Korte A, Todesco M, Grimm DG. Population-aware permutation-based significance thresholds for genome-wide association studies. *Bioinformatics Advances* 4(1):vbae168 (2024), Section 2.2.1, Lemma 1. <https://doi.org/10.1093/bioadv/vbae168>. PMCID: PMC11639184.
