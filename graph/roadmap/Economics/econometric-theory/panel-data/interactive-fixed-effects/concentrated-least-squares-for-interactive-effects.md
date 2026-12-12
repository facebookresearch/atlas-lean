# Concentrated least squares for interactive fixed effects

In the [interactive fixed effects model](interactive-fixed-effects-model.md), write $W_i(\beta) = Y_i - X_i\beta$ and $W(\beta) = (W_1(\beta), \dots, W_N(\beta))$, a $T \times N$ matrix.

**Theorem.**

1. For fixed $\beta$ and $F$ with $F'F/T = I_r$, the minimum of $\mathrm{SSR}(\beta, F, \Lambda)$ over $\Lambda$ is attained uniquely at $\Lambda' = F'W(\beta)/T$ and equals $\sum_i W_i(\beta)'M_FW_i(\beta)$.
2. For fixed $F$ with $F'F/T = I_r$ and $\sum_i X_i'M_FX_i$ nonsingular, $\beta \mapsto \sum_i W_i(\beta)'M_FW_i(\beta)$ has the unique minimizer $\hat\beta(F) = (\sum_i X_i'M_FX_i)^{-1}\sum_i X_i'M_FY_i$.
3. Consequently, if $(\hat\beta, \hat F, \hat\Lambda)$ minimizes $\mathrm{SSR}$ subject to $F'F/T = I_r$ and $\sum_i X_i'M_{\hat F}X_i$ is nonsingular, then $\hat\beta = \hat\beta(\hat F)$, $\hat\Lambda' = \hat F'W(\hat\beta)/T$, and $\hat F$ maximizes $\operatorname{tr}(F'W(\hat\beta)W(\hat\beta)'F)$ over $F'F/T = I_r$. By [the principal components solution](../../time-series-identification/large-dimensional-factor-models/principal-components-solve-the-least-squares-problem.md), $\sqrt T$ times eigenvectors of $W(\hat\beta)W(\hat\beta)'$ for its $r$ largest eigenvalues is such a maximizer.

**Proof.** (1.) This is part 1 of [the principal components solution](../../time-series-identification/large-dimensional-factor-models/principal-components-solve-the-least-squares-problem.md) applied to the $T \times N$ matrix $W(\beta)$, with $B = \Lambda'$. The minimum there, $\operatorname{tr}(W'W) - T^{-1}\operatorname{tr}(W'FF'W)$, equals $\operatorname{tr}(W'M_FW) = \sum_i W_i'M_FW_i$.

(2.) The function is the quadratic $\sum_i (Y_i - X_i\beta)'M_F(Y_i - X_i\beta)$. Its Hessian is $2\sum_i X_i'M_FX_i$, which is positive semidefinite because $M_F$ is a symmetric idempotent, and nonsingular by hypothesis, hence positive definite. So the function is strictly convex, and its unique minimizer solves $\sum_i X_i'M_F(Y_i - X_i\beta) = 0$, which is $\hat\beta(F)$.

(3.) Fix $F = \hat F$. Then $(\hat\beta, \hat\Lambda)$ minimizes $\mathrm{SSR}(\cdot, \hat F, \cdot)$. By part 1, $\hat\Lambda$ is the unique minimizer at $\hat\beta$, and $\hat\beta$ minimizes the concentrated function of part 2, so $\hat\beta = \hat\beta(\hat F)$. Fix instead $\beta = \hat\beta$. Then $\hat F$ minimizes

$$
\sum_i W_i(\hat\beta)'M_FW_i(\hat\beta) = \operatorname{tr}(W'W) - T^{-1}\operatorname{tr}(F'WW'F)
$$

over $F'F/T = I_r$, so it maximizes $\operatorname{tr}(F'WW'F)$.

The source derives these equations in Section 3.2 ((10), (11), (13)) and the eigenvector equation (12); this page states the reduction without the normalization (7), which only selects a rotation of $\hat F$ and does not change $M_{\hat F}$ or the minimized objective.

## Depends on

- [Panel data models with interactive fixed effects](interactive-fixed-effects-model.md)
- [Principal components solve the factor least squares problem](../../time-series-identification/large-dimensional-factor-models/principal-components-solve-the-least-squares-problem.md)

## Proof depends on

No page prerequisites beyond those under Depends on.

## Sources

- J. Bai, "Panel data models with interactive fixed effects", *Econometrica* 77(4):1229–1279, 2009, <https://doi.org/10.3982/ECTA6135>: Section 3.2, equations (8)–(13).
