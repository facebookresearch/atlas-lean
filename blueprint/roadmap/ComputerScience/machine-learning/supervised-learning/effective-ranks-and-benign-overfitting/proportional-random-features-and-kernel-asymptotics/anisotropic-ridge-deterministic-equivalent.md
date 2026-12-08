# Anisotropic deterministic equivalent for proportional-limit ridge regression

For linear ridge regression with general population covariance $\Sigma$ whose empirical spectral distribution converges to $H$ in the proportional limit $p / n \to \gamma \in (0, \infty)$, the asymptotic prediction risk is given explicitly by the Silverstein companion Stieltjes transform $v(-\lambda)$ and its derivative.

Let $n, p \to \infty$ with $p / n \to \gamma \in (0, \infty)$, let covariates $x_i = \Sigma_p^{1/2} z_i$ where $z_i$ has i.i.d. mean-zero unit-variance entries with uniformly bounded $12$-th moments (Dobriban–Wager Theorem 2.1), and suppose the empirical eigenvalue distribution of $\Sigma_p \succ 0$ converges weakly to a compactly supported probability measure $H$ on $[c_0, C_0] \subset (0, \infty)$. Let $y_i = \langle x_i, \beta^* \rangle + \varepsilon_i$ with independent noise of variance $\sigma^2 > 0$, and suppose the signal $\beta^*$ satisfies $\mathbb{E}[\beta^* (\beta^*)^\top] = (r^2 / p) I_p$ ($r^2 \ge 0$). Denote the conditional out-of-sample excess risk by $R_X(\hat{\beta}_\lambda; \beta^*) = \mathbb{E}_{x, \varepsilon}[(\langle x, \hat{\beta}_\lambda - \beta^* \rangle)^2 \mid X]$.

For any fixed ridge parameter $\lambda > 0$, let $v(-\lambda) > 0$ be the unique positive solution of the **Silverstein fixed-point equation**

$$
\frac{1}{v(-\lambda)} = \lambda + \gamma \int \frac{s}{1 + s \, v(-\lambda)} \, dH(s),
$$

and let $v'(-\lambda) = \frac{d}{dz} v(z)\big|_{z = -\lambda} > 0$. Then (Dobriban–Wager Theorem 2.1, part 2) the expected excess prediction risk of $\hat{\beta}_\lambda = (\frac{1}{n} X^\top X + \lambda I_p)^{-1} \frac{1}{n} X^\top y$ converges almost surely to

$$
\lim_{n, p \to \infty} \mathbb{E}_{\beta^*}\bigl[R_X(\hat{\beta}_\lambda; \beta^*)\bigr] = \sigma^2 \left(\frac{v'(-\lambda)}{v(-\lambda)^2} - 1\right) + r^2 \left(\frac{1}{\gamma \, v(-\lambda)} - \frac{\lambda \, v'(-\lambda)}{\gamma \, v(-\lambda)^2}\right),
$$

and at the optimal ridge parameter $\lambda^* = \gamma \sigma^2 / r^2$ (for $r > 0$), this simplifies to $R(\lambda^*) = \sigma^2 \bigl(\frac{1}{\lambda^* v(-\lambda^*)} - 1\bigr)$. Corresponding non-isotropic deterministic equivalents for ridgeless interpolation ($\gamma > 1$) and small-ridge regression ($\lambda > n^{-2/3 + 1/M}$) are established by Hastie, Montanari, Rosset, and Tibshirani (Theorems 2–3 and Theorems 5–6).

## Depends on

- [Proportional-asymptotic double descent for isotropic ridgeless regression](../double-descent-and-overparameterized-regression/asymptotic-double-descent-isotropic-linear.md)
- [Optimal ridge regularization eliminates the isotropic double-descent peak](../double-descent-and-overparameterized-regression/optimal-ridge-beats-ridgeless-isotropically.md)
- [Stieltjes transform of a probability measure](../../../../../Probability/high-dimensional-probability/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/stieltjes-transform-and-inversion.md)

## Proof depends on

- [Marchenko–Pastur theorem for sample covariance matrices](../../../../../Probability/high-dimensional-probability/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/marchenko-pastur-law-for-sample-covariance.md)
- [Stieltjes transforms and weak convergence](../../../../../Probability/high-dimensional-probability/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/stieltjes-transform-weak-convergence-criterion.md)
- [Finite-sample bias–variance decomposition of ridgeless regression](../double-descent-and-overparameterized-regression/finite-sample-bias-variance-of-ridgeless-regression.md)

## Expansion

A complete expansion proves Theorem 2.1 of Dobriban and Wager (2018) and Theorems 2–3 / 5–6 of Hastie, Montanari, Rosset, and Tibshirani (2022) in three steps:

1. **Silverstein companion Stieltjes limit.** Establish almost sure convergence of the empirical spectral distribution of $\frac{1}{n} X^\top X$ to the deformed Marchenko–Pastur law characterized by the Silverstein fixed-point equation for $v(z)$.
2. **Trace-derivative representation of ridge bias and variance.** Express the finite-sample variance $\frac{\sigma^2}{n} \operatorname{Tr}\bigl(\hat{\Sigma}(\hat{\Sigma} + \lambda I_p)^{-2} \Sigma_p\bigr)$ and isotropic-prior bias $\frac{r^2 \lambda^2}{p} \operatorname{Tr}\bigl((\hat{\Sigma} + \lambda I_p)^{-2} \Sigma_p\bigr)$ via the derivative $\frac{d}{d\lambda}$ of the deterministic resolvent equivalent.
3. **Anisotropic ridgeless extension.** Establish the $\gamma > 1$ minimum-norm ridgeless limit via Hastie–Montanari–Rosset–Tibshirani Theorems 2–3 and small-ridge equivalents via Theorems 5–6.

## Sources

- E. Dobriban and S. Wager, *High-dimensional asymptotics of prediction: ridge regression and classification*, The Annals of Statistics 46(1) (2018), 247–279, Theorem 2.1 (part 2). <https://doi.org/10.1214/17-AOS1549>
- T. Hastie, A. Montanari, S. Rosset, and R. J. Tibshirani, *Surprises in high-dimensional ridgeless least squares interpolation*, The Annals of Statistics 50(2) (2022), 949–986, Theorems 2–3 and Theorems 5–6. <https://doi.org/10.1214/21-AOS2133>
