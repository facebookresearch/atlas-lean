# Bias and variance of the CPC estimator in GWAS

This page asks how biased and how variable the corrected population correction (CPC) estimate of one variant's effect is in a genome-wide association study, when phenotypes follow a joint linear model in all variants and the principal components come from the genotypes without the tested variant.

**Model.** Phenotypes $Y \in \mathbb{R}^n$ follow the joint linear model $Y = X\beta + \varepsilon$, $\varepsilon \sim N(0, \sigma^2 I_n)$, with a deterministic, centred and normalised genotype matrix $X \in \mathbb{R}^{n \times p}$, typically $n \ll p$, and effect vector $\beta \in \mathbb{R}^p$. The target is the effect $\beta_1$ of one variant $X_{\cdot 1}$, the first column of $X$. For a matrix $A$, $A_{(-1)}$ is $A$ without its first column and $A_{s:j}$ keeps its columns $s$ to $j$. In the same way, $\beta_{(-1)} = (\beta_2, \dots, \beta_p)^{\top}$ and $\gamma_{s:j}$ keeps the entries $s$ to $j$ of a vector $\gamma$. $\|\cdot\|$ is the Euclidean norm and $I = I_n$ is the identity matrix.

- **Corrected population correction (CPC).** Take the SVD $X_{(-1)} = U\Sigma V^{\top}$ of the genotype matrix *without* the tested variant (rank $r$). Here $U \in \mathbb{R}^{n \times r}$ and $V$ have orthonormal columns, and $\Sigma$ is the $r \times r$ diagonal matrix of the positive singular values in decreasing order. For some $k \le r$, fit $Y = X_{\cdot 1}\alpha + U_{1:k}\gamma_{1:k} + e$ by least squares with the top $k$ principal components $U_{1:k}$. The CPC estimator $\hat\alpha$ is the fitted coefficient of $X_{\cdot 1}$. This is the simplest form of leave-one-chromosome-out.

Write the background signal as $X_{(-1)}\beta_{(-1)} = U\gamma$, i.e. $\gamma = \Sigma V^{\top}\beta_{(-1)} \in \mathbb{R}^r$, so that $\mathbb{E}Y = X_{\cdot 1}\beta_1 + U\gamma$. Let $P = U_{1:k}U_{1:k}^{\top}$. Assume the non-collinearity condition $D = X_{\cdot 1}^{\top}(I-P)X_{\cdot 1} > 0$, that is, the tested variant is not in the span of the chosen components, so the least-squares fit has a unique solution. Write $\mathrm{bias}(\hat\alpha) = \mathbb{E}(\hat\alpha) - \beta_1$ and $\mathrm{Var}(\hat\alpha)$ for the bias and the variance of $\hat\alpha$ over the noise $\varepsilon$.

**Theorem.** The CPC estimator satisfies

$$\mathrm{bias}(\hat\alpha) = \frac{X_{\cdot 1}^{\top}U_{(k+1):r}\,\gamma_{(k+1):r}}{X_{\cdot 1}^{\top}X_{\cdot 1} - \|X_{\cdot 1}^{\top}U_{1:k}\|^2}, \qquad \mathrm{Var}(\hat\alpha) = \frac{\sigma^2}{X_{\cdot 1}^{\top}X_{\cdot 1} - \|X_{\cdot 1}^{\top}U_{1:k}\|^2} .$$

The bias comes only from the part of the background signal outside the chosen components. CPC's bias vanishes when $k = r$ or the tested variant is orthogonal to the omitted components.

## Depends on

None.

## Proof depends on

- [Frisch–Waugh–Lovell theorem, existence](../exists-frisch-waugh-lovell.md)

## Expansion

The estimator is a coefficient in an ordinary least-squares fit with orthonormal nuisance regressors. So by the Frisch–Waugh–Lovell theorem $\hat\alpha = \frac{X_{\cdot 1}^{\top}(I - P)Y}{X_{\cdot 1}^{\top}(I - P)X_{\cdot 1}}$, with $P$ the projection onto the chosen components. This gives the variance $\sigma^2/(\|X_{\cdot 1}\|^2 - \|X_{\cdot 1}^{\top}U_{1:k}\|^2)$. It also gives the bias by substituting $\mathbb{E}Y = X_{\cdot 1}\beta_1 + U\gamma$, so that the bias is $[X_{\cdot 1}^{\top}(I-P)\mathbb E Y - \beta_1 X_{\cdot 1}^{\top}(I-P)X_{\cdot 1}]/X_{\cdot 1}^{\top}(I-P)X_{\cdot 1}$.

## Sources

- The Tien Mai and Pierre Alquier, "Understanding the Population Structure Correction Regression", in *Proceedings of the 4th International Conference on Statistics: Theory and Applications (ICSTA 2022)*, Avestia Publishing (2022), paper 114, <https://doi.org/10.11159/icsta22.114>. Numbering as in the preprint arXiv:2108.05655v1, <https://arxiv.org/abs/2108.05655v1>: Theorem 1.
