# Bias and variance of the PSC estimator in GWAS

This page asks how biased and how variable the population structure correction (PSC) estimate of one variant's effect is in a genome-wide association study, when phenotypes follow a joint linear model in all variants and the principal components come from the full genotype matrix, tested variant included.

**Model.** Phenotypes $Y \in \mathbb{R}^n$ follow the joint linear model $Y = X\beta + \varepsilon$, $\varepsilon \sim N(0, \sigma^2 I_n)$, with a deterministic, centred and normalised genotype matrix $X \in \mathbb{R}^{n \times p}$, typically $n \ll p$, and effect vector $\beta \in \mathbb{R}^p$. The target is the effect $\beta_1$ of one variant $X_{\cdot 1}$, the first column of $X$. For a matrix $A$, $A_{(-1)}$ is $A$ without its first column and $A_{s:j}$ keeps its columns $s$ to $j$. In the same way, $\beta_{(-1)} = (\beta_2, \dots, \beta_p)^{\top}$ and $\bar\gamma_{s:j}$ keeps the entries $s$ to $j$ of a vector $\bar\gamma$. $\|\cdot\|$ is the Euclidean norm and $I = I_n$ is the identity matrix.

- **Population structure correction (PSC).** Take the singular value decomposition $X = \bar U\bar\Sigma\bar V^{\top}$ of the full genotype matrix (rank $\bar r$; $X^{\top}X$ is the kinship matrix). Here $\bar U \in \mathbb{R}^{n \times \bar r}$ and $\bar V$ have orthonormal columns, and $\bar\Sigma$ is the $\bar r \times \bar r$ diagonal matrix of the positive singular values in decreasing order. For some $k \le \bar r$, fit $Y = X_{\cdot 1}\bar\alpha + \bar U_{1:k}\bar\gamma_{1:k} + \bar e$ by least squares with the top $k$ principal components $\bar U_{1:k}$. The PSC estimator $\hat{\bar\alpha}$ is the fitted coefficient of $X_{\cdot 1}$.

Write the full mean as $X\beta = \bar U\bar\gamma$, i.e. $\bar\gamma = \bar\Sigma\bar V^{\top}\beta \in \mathbb{R}^{\bar r}$ (all of $\beta$, including $\beta_1$), and the background signal as $X_{(-1)}\beta_{(-1)}$. Let $\bar P = \bar U_{1:k}\bar U_{1:k}^{\top}$. Assume the non-collinearity condition $\bar D = X_{\cdot 1}^{\top}(I-\bar P)X_{\cdot 1} > 0$, that is, the tested variant is not in the span of the chosen components, so the least-squares fit has a unique solution. Write $\mathrm{bias}(\hat{\bar\alpha}) = \mathbb{E}(\hat{\bar\alpha}) - \beta_1$ and $\mathrm{Var}(\hat{\bar\alpha})$ for the bias and the variance of $\hat{\bar\alpha}$ over the noise $\varepsilon$.

**Theorem.** The PSC estimator satisfies

$$\mathrm{bias}(\hat{\bar\alpha}) = \frac{X_{\cdot 1}^{\top}\big(\bar U_{(k+1):\bar r}\,\bar\gamma_{(k+1):\bar r} - X_{\cdot 1}\beta_1\big) + \beta_1\|X_{\cdot 1}^{\top}\bar U_{1:k}\|^2}{X_{\cdot 1}^{\top}X_{\cdot 1} - \|X_{\cdot 1}^{\top}\bar U_{1:k}\|^2} = \frac{X_{\cdot 1}^{\top}(I - \bar P)X_{(-1)}\beta_{(-1)}}{\bar D}, \qquad \mathrm{Var}(\hat{\bar\alpha}) = \frac{\sigma^2}{X_{\cdot 1}^{\top}X_{\cdot 1} - \|X_{\cdot 1}^{\top}\bar U_{1:k}\|^2}.$$

The sign in the numerator matters. Expanding $-\beta_1\bar D$ gives $+\beta_1\|X_{\cdot 1}^{\top}\bar U_{1:k}\|^2$, and the $\beta_1$ terms cancel against $X_{\cdot 1}^{\top}(I-\bar P)X_{\cdot 1}\beta_1$, which leaves the background form on the right. This $+$ sign is the one that the source's proof derives (Appendix A.2). The printed statement of its Theorem 2 has $-$ there, which is a typo. In particular, the estimator is unbiased when only the tested variant contributes to the mean ($\beta_{(-1)} = 0$), and its bias comes only from the part of the background signal outside the chosen components.

## Depends on

None.

## Proof depends on

- [Frisch–Waugh–Lovell theorem, existence](../exists-frisch-waugh-lovell.md)

## Expansion

The estimator is a coefficient in an ordinary least-squares fit with orthonormal nuisance regressors. So by the Frisch–Waugh–Lovell theorem $\hat{\bar\alpha} = \frac{X_{\cdot 1}^{\top}(I - \bar P)Y}{X_{\cdot 1}^{\top}(I - \bar P)X_{\cdot 1}}$, with $\bar P$ the projection onto the chosen components. This gives the variance $\sigma^2/(\|X_{\cdot 1}\|^2 - \|X_{\cdot 1}^{\top}\bar U_{1:k}\|^2)$. It also gives the bias by substituting $\mathbb E Y = \bar U\bar\gamma$, so that the bias is $[X_{\cdot 1}^{\top}(I-\bar P)\mathbb E Y - \beta_1 X_{\cdot 1}^{\top}(I-\bar P)X_{\cdot 1}]/X_{\cdot 1}^{\top}(I-\bar P)X_{\cdot 1}$.

## Sources

- The Tien Mai and Pierre Alquier, "Understanding the Population Structure Correction Regression", in *Proceedings of the 4th International Conference on Statistics: Theory and Applications (ICSTA 2022)*, Avestia Publishing (2022), paper 114, <https://doi.org/10.11159/icsta22.114>. Numbering as in the preprint arXiv:2108.05655v1, <https://arxiv.org/abs/2108.05655v1>: Theorem 2 and Appendix A.2 (proof of Theorem 2).
