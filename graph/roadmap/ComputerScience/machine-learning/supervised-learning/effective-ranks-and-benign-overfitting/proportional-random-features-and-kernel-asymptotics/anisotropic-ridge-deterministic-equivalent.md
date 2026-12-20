# Anisotropic deterministic equivalent for proportional-limit ridge regression

For linear ridge regression with general population covariance $\Sigma$ whose empirical spectral distribution converges to $H$ in the proportional limit $p / n \to \gamma \in (0, \infty)$, the asymptotic prediction risk is given explicitly by the Silverstein companion Stieltjes transform $v(-\lambda)$ and its derivative.

Let $n, p \to \infty$ with $p / n \to \gamma \in (0, \infty)$, let covariates $x_i = \Sigma_p^{1/2} z_i$ where $z_i$ has i.i.d. mean-zero unit-variance entries with uniformly bounded $12$-th moments (Dobriban–Wager Theorem 2.1), and suppose $\|\Sigma_p\|_{\mathrm{op}} \le C$ for all $p$ and the spectral distribution of $\Sigma_p$ converges weakly to a probability measure $H$ on $[0, \infty)$. Let $y_i = \langle x_i, \beta^* \rangle + \varepsilon_i$ with independent centered noise of variance one, independent of the other random quantities, and suppose $\beta^*$ is random with $\mathbb{E}[\beta^*] = 0$ and $\operatorname{Var}(\beta^*) = (\alpha^2 / p) I_p$ ($\alpha > 0$). Denote by $r_\lambda(X) = \mathbb{E}[(y - \langle x, \hat{\beta}_\lambda \rangle)^2 \mid X]$ the predictive risk at an independent test pair $(x, y)$.

For any fixed ridge parameter $\lambda > 0$, let $v(-\lambda) > 0$ be the unique positive solution of the **Silverstein fixed-point equation**

$$
\frac{1}{v(-\lambda)} = \lambda + \gamma \int \frac{s}{1 + s \, v(-\lambda)} \, dH(s),
$$

and let $v'(-\lambda)$ be the derivative $v'(z)$ at $z = -\lambda$. Then (Dobriban–Wager Theorem 2.1) for any $\lambda > 0$ the predictive risk of $\hat{\beta}_\lambda = (\frac{1}{n} X^\top X + \lambda I_p)^{-1} \frac{1}{n} X^\top y$ converges almost surely to

$$
R_\lambda(H, \alpha^2, \gamma) = \frac{1}{\lambda v(-\lambda)} \left\{ 1 + \left( \frac{\lambda \alpha^2}{\gamma} - 1 \right) \left( 1 - \frac{\lambda v'(-\lambda)}{v(-\lambda)} \right) \right\},
$$

the choice $\lambda^* = \gamma / \alpha^2$ minimizes $R_\lambda$, and $R_{\lambda^*} = 1 / (\lambda^* v(-\lambda^*))$. Corresponding non-isotropic deterministic equivalents for ridgeless interpolation ($\gamma > 1$) and small-ridge regression ($\lambda > n^{-2/3 + 1/M}$) are established by Hastie, Montanari, Rosset, and Tibshirani (Theorems 2–3 and Theorems 5–6).

## Depends on

- [Proportional-asymptotic double descent for isotropic ridgeless regression](../double-descent-and-overparameterized-regression/asymptotic-double-descent-isotropic-linear.md)
- [Optimal ridge regularization eliminates the isotropic double-descent peak](../double-descent-and-overparameterized-regression/optimal-ridge-beats-ridgeless-isotropically.md)
- [Stieltjes transform of a probability measure](../../../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/stieltjes-transform-and-inversion.md)

## Proof depends on

- [Marchenko–Pastur theorem for sample covariance matrices](../../../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/marchenko-pastur-law-for-sample-covariance.md)
- [Stieltjes transforms and weak convergence](../../../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/stieltjes-transform-weak-convergence-criterion.md)
- [Finite-sample bias–variance decomposition of ridgeless regression](../double-descent-and-overparameterized-regression/finite-sample-bias-variance-of-ridgeless-regression.md)

## Expansion

A complete expansion proves Theorem 2.1 of Dobriban and Wager (2018) and Theorems 2–3 / 5–6 of Hastie, Montanari, Rosset, and Tibshirani (2022) in three steps:

1. **Silverstein companion Stieltjes limit.** Establish almost sure convergence of the empirical spectral distribution of $\frac{1}{n} X^\top X$ to the deformed Marchenko–Pastur law characterized by the Silverstein fixed-point equation for $v(z)$.
2. **Trace-derivative representation of ridge bias and variance.** Express the finite-sample variance $\frac{\sigma^2}{n} \operatorname{Tr}\bigl(\hat{\Sigma}(\hat{\Sigma} + \lambda I_p)^{-2} \Sigma_p\bigr)$ and isotropic-prior bias $\frac{r^2 \lambda^2}{p} \operatorname{Tr}\bigl((\hat{\Sigma} + \lambda I_p)^{-2} \Sigma_p\bigr)$ via the derivative $\frac{d}{d\lambda}$ of the deterministic resolvent equivalent.
3. **Anisotropic ridgeless extension.** Establish the $\gamma > 1$ minimum-norm ridgeless limit via Hastie–Montanari–Rosset–Tibshirani Theorems 2–3 and small-ridge equivalents via Theorems 5–6.

## Sources

- E. Dobriban and S. Wager, *High-dimensional asymptotics of prediction: ridge regression and classification*, The Annals of Statistics 46(1) (2018), 247–279, Theorem 2.1 (part 2). <https://doi.org/10.1214/17-AOS1549>
- T. Hastie, A. Montanari, S. Rosset, and R. J. Tibshirani, *Surprises in high-dimensional ridgeless least squares interpolation*, The Annals of Statistics 50(2) (2022), 949–986, Theorems 2–3 and Theorems 5–6. <https://doi.org/10.1214/21-AOS2133>
