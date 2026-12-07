# Exact finite-sample double descent for isotropic Gaussian regression

For isotropic Gaussian covariates and Gaussian noise, minimum-norm least squares has exact total test risk $\sigma^2(1 + p/(n-p-1))$ for $p \le n-2$, infinite risk at $p \in \{n-1,n,n+1\}$, and $\|\beta^*\|_2^2(1-n/p) + \sigma^2(1 + n/(p-n-1))$ for $p \ge n+2$.

Let $n, p \ge 1$, let $x_1, \dots, x_n, x_0 \sim \mathcal{N}(0, I_p)$ be i.i.d., and let $y_i = \langle x_i, \beta^* \rangle + \varepsilon_i$ where $\beta^* \in \mathbb{R}^p$ and $\varepsilon_1, \dots, \varepsilon_n \sim \mathcal{N}(0, \sigma^2)$ ($\sigma > 0$) are i.i.d. and independent of $X$.

Then the total test risk $\mathbb{E}[(y_0 - \langle x_0, \hat{\beta}_{\mathrm{MN}} \rangle)^2]$, for a test pair $(x_0, y_0)$ from the same model independent of the training data, satisfies the exact finite-sample formula (Belkin, Hsu and Xu, Theorem 1, with all features used):

$$
\mathbb{E}\bigl[(y_0 - \langle x_0, \hat{\beta}_{\mathrm{MN}} \rangle)^2\bigr] =
\begin{cases}
\sigma^2 \left(1 + \dfrac{p}{n - p - 1}\right), & \text{if } p \le n - 2, \\[8pt]
+\infty, & \text{if } p \in \{n - 1,\, n,\, n + 1\}, \\[8pt]
\|\beta^*\|_2^2 \left(1 - \dfrac{n}{p}\right) + \sigma^2 \left(1 + \dfrac{n}{p - n - 1}\right), & \text{if } p \ge n + 2.
\end{cases}
$$

In particular, for fixed $n \ge 3$, as the parameter count $p$ increases, the risk rises to a pole at the interpolation threshold $p \approx n$ and then decreases in the overparameterized regime $p \ge n + 2$ whenever $\sigma^2$ dominates the bias increment, exhibiting finite-sample double descent. The proof uses the inverse-Wishart trace identity $\mathbb{E}[\operatorname{tr}(W_m(\nu, I_m)^{-1})] = m / (\nu - m - 1)$ for $\nu \ge m + 2$ (infinite for $m \le \nu \le m + 1$) and $O(p)$-invariance of the uniform rank-$n$ projection $P_X$, which yields $\mathbb{E}[I_p - P_X] = (1 - n/p) I_p$.

## Depends on

- [Minimum-norm ridgeless linear regression estimator](minimum-norm-interpolating-linear-estimator.md)
- [Finite-sample bias–variance decomposition of ridgeless regression](finite-sample-bias-variance-of-ridgeless-regression.md)

## Proof depends on

- [Minimum-norm ridgeless linear regression estimator](minimum-norm-interpolating-linear-estimator.md)
- [Finite-sample bias–variance decomposition of ridgeless regression](finite-sample-bias-variance-of-ridgeless-regression.md)

## Sources

- M. Belkin, D. Hsu, and J. Xu, *Two models of double descent for weak features*, SIAM Journal on Mathematics of Data Science 2(4) (2020), 1167–1180, Theorem 1 (total risk includes the additive noise floor $\sigma^2$). <https://doi.org/10.1137/20M1336072>
- T. Hastie, A. Montanari, S. Rosset, and R. J. Tibshirani, *Surprises in high-dimensional ridgeless least squares interpolation*, The Annals of Statistics 50(2) (2022), 949–986, Section 2. <https://doi.org/10.1214/21-AOS2133>
