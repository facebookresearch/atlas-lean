# Invariance of GLM association tests under block-triangular reparametrization of the design

Let $Y$ be an $n$-vector of responses following a generalized linear model $g(E[Y]) = X\beta$ with a fixed link $g$. Consider two full-column-rank $n \times p$ design matrices split into $p - q$ secondary columns (not tested, including any intercept) and $q$ primary columns (tested),

$$X_1 = (X_{11}, X_{12}), \qquad X_2 = (X_{21}, X_{22}),$$

with null hypotheses $H_0^{(1)} : \beta_{12} = 0$ and $H_0^{(2)} : \beta_{22} = 0$ on the primary coefficients. The joint response density depends on the coefficients only through the linear predictor $X\beta$, which ranges over an open set, and its logarithm is twice continuously differentiable there.

**Theorem.** Suppose there is an invertible block upper-triangular matrix

$$T = \begin{pmatrix} T_{11} & T_{12} \\ 0 & T_{22} \end{pmatrix}, \qquad T_{11} \in \mathbb{R}^{(p-q)\times(p-q)},\ T_{22} \in \mathbb{R}^{q \times q},$$

with $X_2 = X_1 T$, i.e. $X_{21} = X_{11}T_{11}$ and $X_{22} = X_{11}T_{12} + X_{12}T_{22}$. Fix an observed response $y$, and let $\hat\beta$ and $\hat\beta_0$ maximize the log-likelihood under $X_1$ over the full model and over $H_0^{(1)}$ respectively, with positive likelihood at both, square-integrable scores and nonsingular Fisher information there. Then $T^{-1}\hat\beta$ and $T^{-1}\hat\beta_0$ maximize the log-likelihood under $X_2$ over the full model and over $H_0^{(2)}$, and the likelihood-ratio, Wald and score statistics for $H_0^{(1)}$ under $X_1$, computed at $\hat\beta$ and $\hat\beta_0$, equal those for $H_0^{(2)}$ under $X_2$, computed at $T^{-1}\hat\beta$ and $T^{-1}\hat\beta_0$.

The primary columns need not be linear transformations of each other: $X_{22}$ may differ from $X_{12}T_{22}$ by any combination of the secondary columns.

## Sources

- B. Chen, R. V. Craiu, L. J. Strug and L. Sun, "The X factor: A robust and powerful approach to X-chromosome-inclusive whole-genome association studies", Genetic Epidemiology 45 (2021), 694, <https://doi.org/10.1002/gepi.22422> (PMC9292551). Section 2, Theorem 1 (proof in Supporting Information Appendix A).
