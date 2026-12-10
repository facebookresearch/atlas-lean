# CPC variance is at most PSC variance

This page compares the variances of two principal-component corrections for estimating one variant's effect in a genome-wide association study. The components come either from the genotypes without the tested variant (CPC) or from the full genotype matrix (PSC).

**Model.** Phenotypes $Y \in \mathbb{R}^n$ follow the joint linear model $Y = X\beta + \varepsilon$, $\varepsilon \sim N(0, \sigma^2 I_n)$, with a deterministic, centred and normalised genotype matrix $X \in \mathbb{R}^{n \times p}$, typically $n \ll p$, and effect vector $\beta \in \mathbb{R}^p$. The target is the effect $\beta_1$ of one variant $X_{\cdot 1}$, the first column of $X$. For a matrix $A$, $A_{(-1)}$ is $A$ without its first column and $A_{1:k}$ keeps its first $k$ columns. $I = I_n$ is the identity matrix.

- **Population structure correction (PSC).** Take the singular value decomposition $X = \bar U\bar\Sigma\bar V^{\top}$ of the full genotype matrix (rank $\bar r$; $X^{\top}X$ is the kinship matrix). Here $\bar U$ and $\bar V$ have orthonormal columns, and $\bar\Sigma$ is the diagonal matrix of the positive singular values in decreasing order. Fit $Y = X_{\cdot 1}\bar\alpha + \bar U_{1:k}\bar\gamma + \bar e$ by least squares with the top $k$ principal components. The PSC estimator $\hat{\bar\alpha}$ is the fitted coefficient of $X_{\cdot 1}$.
- **Corrected population correction (CPC).** Take the SVD $X_{(-1)} = U\Sigma V^{\top}$ of the genotype matrix *without* the tested variant (rank $r$), with $U$ and $V$ with orthonormal columns and $\Sigma$ the diagonal matrix of the positive singular values in decreasing order. Fit $Y = X_{\cdot 1}\alpha + U_{1:k}\gamma + e$ by least squares. The CPC estimator $\hat\alpha$ is the fitted coefficient of $X_{\cdot 1}$. This is the simplest form of leave-one-chromosome-out.

Both fits use the same number $k$ of components, with $k \le r$ and $k \le \bar r$. Let $P = U_{1:k}U_{1:k}^{\top}$ and $\bar P = \bar U_{1:k}\bar U_{1:k}^{\top}$. Assume the non-collinearity conditions $D = X_{\cdot 1}^{\top}(I-P)X_{\cdot 1} > 0$ and $\bar D = X_{\cdot 1}^{\top}(I-\bar P)X_{\cdot 1} > 0$, that is, the tested variant is not in the span of the chosen components, so each least-squares fit has a unique solution. $\mathrm{Var}$ is the variance over the noise $\varepsilon$.

**Theorem.** $\mathrm{Var}(\hat\alpha) \le \mathrm{Var}(\hat{\bar\alpha})$: removing the tested variant before computing principal components never increases the variance.

The estimators differ through the components used. Those of the full $X$ partly contain the tested variant, which lowers the residual norm $\bar D$ that sets the variance.

## Depends on

- [Bias and variance of the CPC estimator in GWAS](bias-and-variance-of-the-cpc-estimator-in-gwas.md)
- [Bias and variance of the PSC estimator in GWAS](bias-and-variance-of-the-psc-estimator-in-gwas.md)

## Proof depends on

- [Bias and variance of the CPC estimator in GWAS](bias-and-variance-of-the-cpc-estimator-in-gwas.md)
- [Bias and variance of the PSC estimator in GWAS](bias-and-variance-of-the-psc-estimator-in-gwas.md)

## Expansion

Both variances are $\sigma^2$ divided by the residual norm of $X_{\cdot 1}$ after the chosen components are projected out, $\sigma^2/D$ for CPC and $\sigma^2/\bar D$ for PSC. For the variance comparison, the components of $X_{(-1)}$ explain less of $X_{\cdot 1}$ than those of $X$, which contain $X_{\cdot 1}$, so the residual norm in the denominator is larger.

## Sources

- The Tien Mai and Pierre Alquier, "Understanding the Population Structure Correction Regression", in *Proceedings of the 4th International Conference on Statistics: Theory and Applications (ICSTA 2022)*, Avestia Publishing (2022), paper 114, <https://doi.org/10.11159/icsta22.114>. Numbering as in the preprint arXiv:2108.05655v1, <https://arxiv.org/abs/2108.05655v1>: Theorem 3.
