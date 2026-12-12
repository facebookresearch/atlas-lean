# Superconsistency of the OLS cointegrating regression

In a cointegrated bivariate system $y_t = \beta x_t + u_t$ with $x_t \sim I(1)$ and $u_t \sim I(0)$, the ordinary least-squares estimator $\hat{\beta}_T$ converges to the true cointegrating slope at rate $O_p(T^{-1})$ rather than $O_p(T^{-1/2})$, even when $x_t$ and $u_t$ are correlated.

Let $(y_t, x_t)$ be a bivariate cointegrated system from the [Granger representation theorem](granger-representation-theorem-vecm.md) with $y_t = \beta x_t + u_t$, where $x_t$ is $I(1)$ and $u_t$ is stationary $I(0)$ such that $(\Delta x_t, u_t)$ satisfies a joint multivariate functional central limit theorem with long-run variance $\sigma_v^2 > 0$ for $\Delta x_t$, standard Brownian motion limit $W$ for $T^{-1/2} x_{\lfloor Tr \rfloor} / \sigma_v$, and $T^{-1} \sum_{t=1}^{T} x_t u_t = O_p(1)$ (even under contemporaneous endogeneity $\mathbb{E}[\Delta x_t u_t] \neq 0$). Let $\hat{\beta}_T = (\sum_t x_t y_t) / (\sum_t x_t^2)$ be the [OLS estimator](../../../Probability/linear-models-multivariate/ordinary-least-squares/sampling-properties-of-the-ordinary-least-square/ols-estimator.md).

**Theorem (Stock 1987; Engle–Granger 1987).** As $T \to \infty$,

$$
T\bigl(\hat{\beta}_T - \beta\bigr) = \frac{T^{-1} \sum_{t=1}^{T} x_t u_t}{T^{-2} \sum_{t=1}^{T} x_t^2} = O_p(1),
$$

so $\hat{\beta}_T - \beta = O_p(T^{-1})$ (**$T$-superconsistency**, and in particular $T^{1 - \delta}(\hat{\beta}_T - \beta) \xrightarrow{p} 0$ for every $\delta > 0$).

**Proof sketch.** Substituting $y_t = \beta x_t + u_t$ yields $\hat{\beta}_T - \beta = (\sum_t x_t u_t) / (\sum_t x_t^2)$. By the functional CLT and continuous mapping, $T^{-2} \sum_{t=1}^{T} x_t^2$ converges in distribution to $\sigma_v^2 \int_0^1 W(r)^2\, dr > 0$ almost surely, whereas the numerator satisfies $T^{-1} \sum_{t=1}^{T} x_t u_t = O_p(1)$ since $u_t$ is $I(0)$; dividing yields $T(\hat{\beta}_T - \beta) = O_p(1)$.

## Depends on

- [Granger representation theorem and vector error-correction equivalence](granger-representation-theorem-vecm.md)
- [Ordinary least-squares estimator](../../../Probability/linear-models-multivariate/ordinary-least-squares/sampling-properties-of-the-ordinary-least-square/ols-estimator.md)

## Proof depends on

- [Granger representation theorem and vector error-correction equivalence](granger-representation-theorem-vecm.md)
- [Ordinary least-squares estimator](../../../Probability/linear-models-multivariate/ordinary-least-squares/sampling-properties-of-the-ordinary-least-square/ols-estimator.md)
- [Functional CLT for martingale difference arrays in D(\[0,1\])](../../../Probability/central-limit-theorems/aldous-s-tightness-criterion-and-the-functional/tendsto-in-distribution-array-step-proce.md)
- [Continuous mapping theorem, integral form](../../../Probability/convergence-of-measures/continuous-mapping-theorem/continuous-mapping.md)

## Sources

- James H. Stock, "Asymptotic Properties of Least Squares Estimators of Cointegrating Vectors", *Econometrica* 55(5):1035–1056, 1987, [doi:10.2307/1911260](https://doi.org/10.2307/1911260), Theorem 3 (pp. 1043–1047, $T$-superconsistency).
- Robert F. Engle and C. W. J. Granger, "Co-Integration and Error Correction: Representation, Estimation, and Testing", *Econometrica* 55(2):251–276, 1987, [doi:10.2307/1913236](https://doi.org/10.2307/1913236), Section 4, Proposition 1 (p. 262).
