# Dickey–Fuller and Phillips Unit-Root Functional Limit Theorem

**Setting.** Let $y_t = y_{t-1} + u_t$ for $t = 1, \dots, n$ with $y_0 = 0$, and let $\hat\rho$, $t_{\hat\rho}$ and $s^2$ be the least-squares estimator, its $t$-statistic for $\rho = 1$, and the residual variance from the regression of $y_t$ on $y_{t-1}$ without intercept. Let $W$ be a standard Brownian motion on $[0,1]$.

**Theorem (Dickey and Fuller; Phillips).** Assume the innovations satisfy:

- $\mathbb{E}[u_t] = 0$ for all $t$ and $\sup_t \mathbb{E}|u_t|^{\beta} \lt \infty$ for some $\beta \gt 2$;
- the long-run variance $\sigma^2 = \lim_{n\to\infty} n^{-1}\mathbb{E}[S_n^2]$ exists with $\sigma^2 \gt 0$, and $\sigma_u^2 = \lim_{n\to\infty} n^{-1}\sum_{t=1}^n \mathbb{E}[u_t^2]$ exists;
- $\{u_t\}$ is strong mixing with mixing coefficients $\alpha_m$ satisfying $\sum_{m=1}^{\infty} \alpha_m^{1 - 2/\beta} \lt \infty$.

Then, jointly as $n \to \infty$:

1. **Functional CLT.** $n^{-1/2} y_{\lfloor nr \rfloor} \Rightarrow \sigma W(r)$ in $D[0,1]$.

2. **Sample moments.**

    $$
    \frac{1}{n^2}\sum_{t=1}^{n} y_{t-1}^2 \xrightarrow{d} \sigma^2 \int_0^1 W(r)^2\,\mathrm{d}r, \qquad \frac{1}{n}\sum_{t=1}^{n} y_{t-1}u_t \xrightarrow{d} \frac{1}{2}\left(\sigma^2 W(1)^2 - \sigma_u^2\right).
    $$

3. **Coefficient and $t$-statistic.**

    $$
    n(\hat\rho - 1) \xrightarrow{d} \frac{W(1)^2 - \sigma_u^2/\sigma^2}{2\int_0^1 W(r)^2\,\mathrm{d}r}, \qquad t_{\hat\rho} \xrightarrow{d} \frac{\sigma^2 W(1)^2 - \sigma_u^2}{2\sigma\sigma_u\left(\int_0^1 W(r)^2\,\mathrm{d}r\right)^{1/2}} .
    $$

4. **Dickey–Fuller case.** If the $u_t$ are independent and identically distributed with variance $\sigma^2$, then $\sigma_u^2 = \sigma^2$ and the limits reduce to the Dickey–Fuller distributions

    $$
    n(\hat\rho - 1) \xrightarrow{d} \frac{\int_0^1 W(r)\,\mathrm{d}W(r)}{\int_0^1 W(r)^2\,\mathrm{d}r}, \qquad t_{\hat\rho} \xrightarrow{d} \frac{\int_0^1 W(r)\,\mathrm{d}W(r)}{\left(\int_0^1 W(r)^2\,\mathrm{d}r\right)^{1/2}},
    $$

    where $\int_0^1 W\,\mathrm{d}W = \frac{1}{2}\left(W(1)^2 - 1\right)$ is the Itô integral.

5. **Phillips correction.** If $\hat\sigma^2 \xrightarrow{p} \sigma^2$ and $\hat\sigma_u^2 \xrightarrow{p} \sigma_u^2$, for instance $\hat\sigma_u^2 = s^2$ and $\hat\sigma^2$ a Newey–West estimator built from the residuals, then

    $$
    Z_\alpha = n(\hat\rho - 1) - \frac{\hat\sigma^2 - \hat\sigma_u^2}{2 n^{-2}\sum_{t=1}^{n} y_{t-1}^2} \xrightarrow{d} \frac{\int_0^1 W(r)\,\mathrm{d}W(r)}{\int_0^1 W(r)^2\,\mathrm{d}r},
    $$

    so the corrected statistic has the same nonstandard limit as in the independent case, free of nuisance parameters.

In particular $\hat\rho$ is superconsistent at rate $n$, and the limit laws are non-Gaussian, so standard normal critical values are invalid for testing $\rho = 1$. Dickey and Fuller (1979) assumed Gaussian independent and identically distributed innovations; the representation of the limits as functionals of Brownian motion under the weak-dependence conditions above is due to Phillips (1987).

## Depends on

- [Long-Run Variance, Unit-Root and GARCH Models](long-run-variance-unit-root-and-garch-models.md)
- [Newey–West HAC Covariance Matrix Estimator Consistency Theorem](newey-west-hac-covariance-estimator.md)

## Proof depends on

- [Long-Run Variance, Unit-Root and GARCH Models](long-run-variance-unit-root-and-garch-models.md)

## Expansion

- **Invariance principle.** Prove the functional CLT $n^{-1/2} S_{\lfloor nr \rfloor} \Rightarrow \sigma W$ for strong-mixing sequences under the stated moment and mixing conditions (Herrndorf's invariance principle), via finite-dimensional convergence from a mixing CLT plus tightness from maximal moment inequalities.
- **Continuous mapping for the quadratic term.** Write $n^{-2}\sum_{t=1}^n y_{t-1}^2 = \int_0^1 X_n(r)^2\,\mathrm{d}r$ for the step function $X_n(r) = n^{-1/2} y_{\lfloor nr \rfloor}$, and apply the continuous mapping theorem to $x \mapsto \int_0^1 x(r)^2\,\mathrm{d}r$ on $D[0,1]$.
- **Cross term by summation identity.** Use $y_t^2 = y_{t-1}^2 + 2y_{t-1}u_t + u_t^2$ to get $n^{-1}\sum_{t=1}^n y_{t-1}u_t = \frac{1}{2}\big(n^{-1}y_n^2 - n^{-1}\sum_{t=1}^n u_t^2\big)$, then combine $n^{-1/2}y_n \xrightarrow{d} \sigma W(1)$ with a weak law of large numbers $n^{-1}\sum_{t=1}^n u_t^2 \xrightarrow{p} \sigma_u^2$ for mixing sequences.
- **Joint convergence and ratios.** Obtain both sample moments as continuous functionals of the same partial-sum process together with the in-probability limit, so the convergence is joint; since $\int_0^1 W^2 \gt 0$ almost surely, the continuous mapping theorem gives the limits of $n(\hat\rho - 1)$ and, with $s^2 \xrightarrow{p} \sigma_u^2$, of $t_{\hat\rho}$.
- **Correction.** Substitute consistent estimators of $\sigma^2$ and $\sigma_u^2$ and apply Slutsky's lemma; the shift $\frac{1}{2}(\sigma^2 - \sigma_u^2)$ in the cross-term limit cancels exactly, leaving $\frac{1}{2}\sigma^2(W(1)^2 - 1)$ in the numerator.

## Sources

- David A. Dickey and Wayne A. Fuller, "Distribution of the Estimators for Autoregressive Time Series with a Unit Root", *Journal of the American Statistical Association* 74(366a):427–431, 1979, [doi:10.1080/01621459.1979.10482531](https://doi.org/10.1080/01621459.1979.10482531).
- P. C. B. Phillips, "Time Series Regression with a Unit Root", *Econometrica* 55(2):277–301, 1987, [doi:10.2307/1913237](https://doi.org/10.2307/1913237).
