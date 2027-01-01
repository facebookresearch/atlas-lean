# Dickey–Fuller and Phillips unit-root functional limit theorem

**Setting.** Let $y_t = y_{t-1} + u_t$ for $t = 1, \dots, n$ with $y_0 = 0$ be a unit-root autoregression, with partial sums $S_n = \sum_{t=1}^{n} u_t$, and let $\hat\rho$, $\hat u_t$, $s^2$ and $t_{\hat\rho}$ be its least-squares estimator, residuals, residual variance and $t$-statistic for $\rho = 1$, where a ratio with denominator zero is given an arbitrary value. Let $W$ be a standard Brownian motion on $[0,1]$.

**Theorem (Dickey and Fuller; Phillips).** Assume the innovations satisfy:

- $\mathbb{E}[u_t] = 0$ for all $t$ and $\sup_t \mathbb{E}|u_t|^{\beta} \lt \infty$ for some $\beta \gt 2$;
- the long-run variance $\sigma^2 = \lim_{n\to\infty} n^{-1}\mathbb{E}[S_n^2]$ exists with $\sigma^2 \gt 0$, and $\sigma_u^2 = \lim_{n\to\infty} n^{-1}\sum_{t=1}^n \mathbb{E}[u_t^2]$ exists with $\sigma_u^2 \gt 0$;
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

4. **Dickey–Fuller case.** If the $u_t$ are independent and identically distributed with variance $\sigma^2$, then $\sigma_u^2 = \sigma^2$ and

    $$
    n(\hat\rho - 1) \xrightarrow{d} \frac{W(1)^2 - 1}{2\int_0^1 W(r)^2\,\mathrm{d}r}, \qquad t_{\hat\rho} \xrightarrow{d} \frac{W(1)^2 - 1}{2\left(\int_0^1 W(r)^2\,\mathrm{d}r\right)^{1/2}} .
    $$

5. **Phillips correction.** If $\hat\sigma^2 \xrightarrow{p} \sigma^2$ and $\hat\sigma_u^2 \xrightarrow{p} \sigma_u^2$, then

    $$
    Z_\alpha = n(\hat\rho - 1) - \frac{\hat\sigma^2 - \hat\sigma_u^2}{2 n^{-2}\sum_{t=1}^{n} y_{t-1}^2} \xrightarrow{d} \frac{W(1)^2 - 1}{2\int_0^1 W(r)^2\,\mathrm{d}r},
    $$

    so the corrected statistic has the same limit as in the independent case, free of nuisance parameters. For instance, one may take $\hat\sigma_u^2 = s^2$, and $\hat\sigma^2 = s^2_{nl}$, the Bartlett-weighted estimator

    $$
    s^2_{nl} = \frac{1}{n}\sum_{t=1}^{n} \hat u_t^2 + \frac{2}{n}\sum_{\tau=1}^{l}\left(1 - \frac{\tau}{l+1}\right)\sum_{t=\tau+1}^{n} \hat u_t \hat u_{t-\tau},
    $$

    with $l \to \infty$ and $l = o(n^{1/4})$, under the strengthened moment condition $\sup_t \mathbb{E}|u_t|^{2\beta} \lt \infty$ of Phillips (1987, Section 4).

## Depends on

- [Unit-root autoregression and Dickey–Fuller statistics](unit-root-autoregression-and-dickey-fuller-statistics.md)
- [Long-run variance](long-run-variance.md)
- [Strong and uniform mixing coefficients](../../../Probability/central-limit-theorems/functional-clt-for-strong-mixing-sequences/strong-and-uniform-mixing-coefficients.md)
- [Skorokhod space](../../../Probability/central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/skorokhod-space.md)
- [Existence of Brownian motion](../../../Probability/stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)

## Proof depends on

- [Strong-mixing functional central limit theorem](../../../Probability/central-limit-theorems/functional-clt-for-strong-mixing-sequences/strong-mixing-functional-central-limit-theorem.md)
- [Continuous mapping theorem on a Polish space](../../../Probability/convergence-of-measures/continuous-mapping-on-polish-and-outer-approxima/tendsto-map-of-tendsto-of-ae-continuous-2.md)
- [Slutsky's theorem for a random matrix times a random vector](../../../Probability/convergence-of-measures/slutsky-s-theorem-and-the-delta-method/mul-vec-of-tendsto-in-measure-const.md)

## Expansion

- **Invariance principle.** Item 1 is the strong-mixing functional central limit theorem applied to $\{u_t\}$, since $y_t = S_t$.
- **Continuous mapping for the quadratic term.** Write $n^{-2}\sum_{t=1}^n y_{t-1}^2 = \int_0^1 X_n(r)^2\,\mathrm{d}r$ for the step function $X_n(r) = n^{-1/2} y_{\lfloor nr \rfloor}$, and apply the continuous mapping theorem to $x \mapsto \int_0^1 x(r)^2\,\mathrm{d}r$ on $D[0,1]$.
- **Cross term by summation identity.** Use $y_t^2 = y_{t-1}^2 + 2y_{t-1}u_t + u_t^2$ to get $n^{-1}\sum_{t=1}^n y_{t-1}u_t = \frac{1}{2}\big(n^{-1}y_n^2 - n^{-1}\sum_{t=1}^n u_t^2\big)$, then combine $n^{-1/2}y_n \xrightarrow{d} \sigma W(1)$ with a weak law of large numbers $n^{-1}\sum_{t=1}^n u_t^2 \xrightarrow{p} \sigma_u^2$ for strong-mixing sequences.
- **Joint convergence and ratios.** Obtain both sample moments as continuous functionals of the same partial-sum process together with the in-probability limit, so the convergence is joint; since $\int_0^1 W^2 \gt 0$ almost surely, the continuous mapping theorem gives the limits of $n(\hat\rho - 1)$ and, with $s^2 \xrightarrow{p} \sigma_u^2$, of $t_{\hat\rho}$.
- **Correction.** Substitute consistent estimators of $\sigma^2$ and $\sigma_u^2$ and apply Slutsky's theorem; the shift $\frac{1}{2}(\sigma^2 - \sigma_u^2)$ in the cross-term limit cancels exactly, leaving $\frac{1}{2}\sigma^2(W(1)^2 - 1)$ in the numerator.
- **Intended sub-pages.** *Weak law of large numbers for squares of a strong-mixing sequence*, *Limits of the unit-root sample moments*, *Limits of the Dickey–Fuller coefficient and $t$-statistics*, *Phillips $Z_\alpha$ correction*, and *Consistency of the Bartlett-weighted variance estimator for unit-root residuals*.

## Remarks

- The numerator $\frac{1}{2}\left(W(1)^2 - 1\right)$ equals the Itô integral $\int_0^1 W(r)\,\mathrm{d}W(r)$, so the limits in items 4 and 5 are the Dickey–Fuller distributions in their usual form.
- In particular $\hat\rho$ is consistent at rate $n$, and the limit laws are non-Gaussian, so standard normal critical values are invalid for testing $\rho = 1$.
- Dickey and Fuller (1979) assumed Gaussian independent and identically distributed innovations; the representation of the limits as functionals of Brownian motion under the weak-dependence conditions above is due to Phillips (1987).

## Sources

- David A. Dickey and Wayne A. Fuller, *Distribution of the Estimators for Autoregressive Time Series with a Unit Root*, *Journal of the American Statistical Association* 74(366a):427–431, 1979, [doi:10.1080/01621459.1979.10482531](https://doi.org/10.1080/01621459.1979.10482531).
- P. C. B. Phillips, *Time Series Regression with a Unit Root*, *Econometrica* 55(2):277–301, 1987, [doi:10.2307/1913237](https://doi.org/10.2307/1913237).
- Norbert Herrndorf, *A Functional Central Limit Theorem for Weakly Dependent Sequences of Random Variables*, *The Annals of Probability* 12(1):141–153, 1984, [doi:10.1214/aop/1176993379](https://doi.org/10.1214/aop/1176993379).
