# Finite-sample bias–variance decomposition of ridgeless regression

Conditioned on the design matrix $X$, the out-of-sample excess squared risk of the minimum-norm interpolator splits into a squared projection-bias term plus a noise-variance trace term $(\sigma^2/n) \operatorname{tr}(\hat{\Sigma}^+ \Sigma)$.

Let $n, p \ge 1$ and let $(x_i, y_i)$, $i = 1, \dots, n$, be i.i.d. with $x_i \sim P_x$ of mean zero and covariance $\Sigma$, and $y_i = \langle x_i, \beta^* \rangle + \varepsilon_i$ with $\beta^* \in \mathbb{R}^p$ fixed and noise $\varepsilon_i$ independent of $x_i$, of mean zero and variance $\sigma^2$. Let $X \in \mathbb{R}^{n \times p}$ have rows $x_i$, let $\hat{\Sigma} = X^\top X / n$, and let the test covariate $x_0 \sim P_x$ be independent of the training data.

Define the conditional out-of-sample excess risk of $\hat{\beta}_{\mathrm{MN}} = X^+ y$ by

$$
R_X(\hat{\beta}_{\mathrm{MN}}; \beta^*) = \mathbb{E}_{x_0, \varepsilon}\Bigl[\bigl(\langle x_0, \hat{\beta}_{\mathrm{MN}} - \beta^* \rangle\bigr)^2 \,\Big|\, X\Bigr].
$$

Let $\Pi = I_p - \hat{\Sigma}^+ \hat{\Sigma}$ be the orthogonal projection onto the null space of $X$. Then

$$
R_X(\hat{\beta}_{\mathrm{MN}}; \beta^*) = B_X(\hat{\beta}_{\mathrm{MN}}; \beta^*) + V_X(\hat{\beta}_{\mathrm{MN}}),
$$

where the bias and variance components are given exactly by

$$
B_X(\hat{\beta}_{\mathrm{MN}}; \beta^*) = (\beta^*)^\top \Pi\, \Sigma\, \Pi\, \beta^*, \qquad V_X(\hat{\beta}_{\mathrm{MN}}) = \frac{\sigma^2}{n} \operatorname{tr}\bigl(\hat{\Sigma}^+ \Sigma\bigr).
$$

## Depends on

- [Minimum-norm ridgeless linear regression estimator](minimum-norm-interpolating-linear-estimator.md)

## Proof depends on

- [Minimum-norm ridgeless linear regression estimator](minimum-norm-interpolating-linear-estimator.md)

## Sources

- T. Hastie, A. Montanari, S. Rosset, and R. J. Tibshirani, *Surprises in high-dimensional ridgeless least squares interpolation*, The Annals of Statistics 50(2) (2022), 949–986, Section 2, Equation (4), and Lemma 1 (Section 2.3). <https://doi.org/10.1214/21-AOS2133>
