# Finite-sample bias–variance decomposition of ridgeless regression

Conditioned on the design matrix $X$, the out-of-sample excess squared risk of the minimum-norm interpolator splits into a squared projection-bias term plus a noise-variance trace term $\sigma^2 \operatorname{tr}((X^+)^\top \Sigma X^+)$.

Let $n, p \ge 1$, let $X \in \mathbb{R}^{n \times p}$ be a design matrix, and suppose $y = X \beta^* + \varepsilon$ where $\beta^* \in \mathbb{R}^p$ is fixed and the noise vector $\varepsilon \in \mathbb{R}^n$ satisfies $\mathbb{E}[\varepsilon \mid X] = 0$ and $\operatorname{Cov}(\varepsilon \mid X) = \sigma^2 I_n$ ($\sigma \ge 0$). Let a test covariate $x_0 \in \mathbb{R}^p$ independent of $(X, \varepsilon)$ satisfy $\mathbb{E}[x_0] = 0$ and $\operatorname{Cov}(x_0) = \Sigma \succeq 0$.

Define the conditional out-of-sample excess risk of $\hat{\beta}_{\mathrm{MN}} = X^+ y$ by

$$
R_X(\hat{\beta}_{\mathrm{MN}}; \beta^*) = \mathbb{E}_{x_0, \varepsilon}\Bigl[\bigl(\langle x_0, \hat{\beta}_{\mathrm{MN}} - \beta^* \rangle\bigr)^2 \,\Big|\, X\Bigr].
$$

Let $P_X = X^+ X \in \mathbb{R}^{p \times p}$ be the orthogonal projection onto the row space of $X$. Then

$$
R_X(\hat{\beta}_{\mathrm{MN}}; \beta^*) = B_X(\hat{\beta}_{\mathrm{MN}}; \beta^*) + V_X(\hat{\beta}_{\mathrm{MN}}),
$$

where the bias and variance components are given exactly by

$$
B_X(\hat{\beta}_{\mathrm{MN}}; \beta^*) = (\beta^*)^\top (I_p - P_X) \Sigma (I_p - P_X) \beta^*, \qquad V_X(\hat{\beta}_{\mathrm{MN}}) = \sigma^2 \operatorname{tr}\bigl((X^+)^\top \Sigma X^+\bigr).
$$

When $\Sigma = I_p$ and $X$ has full column rank ($p \le n$), $P_X = I_p$ so $B_X = 0$ and $V_X = \sigma^2 \operatorname{tr}((X^\top X)^{-1})$. When $\Sigma = I_p$ and $X$ has full row rank ($p \ge n$), $V_X = \sigma^2 \operatorname{tr}((X X^\top)^{-1})$.

## Depends on

- [Minimum-norm ridgeless linear regression estimator](minimum-norm-interpolating-linear-estimator.md)

## Proof depends on

- [Minimum-norm ridgeless linear regression estimator](minimum-norm-interpolating-linear-estimator.md)

## Sources

- T. Hastie, A. Montanari, S. Rosset, and R. J. Tibshirani, *Surprises in high-dimensional ridgeless least squares interpolation*, The Annals of Statistics 50(2) (2022), 949–986, Section 2, Equation (4). <https://doi.org/10.1214/21-AOS2133>
