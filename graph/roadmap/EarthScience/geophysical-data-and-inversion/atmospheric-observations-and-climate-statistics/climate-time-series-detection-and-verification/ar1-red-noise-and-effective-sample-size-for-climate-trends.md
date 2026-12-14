# AR(1) red-noise sample-mean variance and effective sample size

For a causal AR(1) series $X_t = \rho X_{t-1} + \varepsilon_t$ with $|\rho| < 1$ and i.i.d. innovations, the variance of the $N$-term sample mean has an exact closed form; the effective sample size $N_{\mathrm{eff}} = \sigma^2/\operatorname{Var}(\bar X_N)$ satisfies $N_{\mathrm{eff}}/N \to (1 - \rho)/(1 + \rho)$ and is below $N$ for $\rho > 0$ and $N \ge 2$.

**Setting.** Let $(\varepsilon_t)_{t \in \mathbb{Z}}$ be i.i.d. with mean $0$ and variance $\sigma_\varepsilon^2 > 0$, let $|\rho| < 1$, and let $X_t = \sum_{j \ge 0} \rho^j \varepsilon_{t-j}$ be the causal solution of $X_t = \rho X_{t-1} + \varepsilon_t$. By the [autocovariance of the causal AR(1) process](../../../../Probability/markov-chains/autoregressive-processes/autocovariance-of-a-causal-ar1-process.md), the series converges in $L^2$, the process is stationary, and

$$
\sigma^2 = \operatorname{Var}(X_t) = \frac{\sigma_\varepsilon^2}{1 - \rho^2}, \qquad \operatorname{Cov}(X_t, X_{t+k}) = \sigma^2 \rho^{|k|}, \quad k \in \mathbb{Z} .
$$

For $N \ge 1$ let $\bar X_N = \frac{1}{N}\sum_{t=1}^{N} X_t$ and define the effective sample size $N_{\mathrm{eff}} = \sigma^2/\operatorname{Var}(\bar X_N)$, so that $\bar X_N$ has the variance of a mean of $N_{\mathrm{eff}}$ uncorrelated values; the denominator is positive because $\bar X_N$ contains the innovation $\varepsilon_N$ with coefficient $1/N$, uncorrelated with all other terms, so $\operatorname{Var}(\bar X_N) \ge \sigma_\varepsilon^2/N^2 > 0$.

**Theorem.**

**1. Exact variance of the mean.** For every $N \ge 1$,

$$
\operatorname{Var}(\bar X_N) = \frac{\sigma^2}{N}\Bigl[1 + 2\sum_{k=1}^{N-1}\Bigl(1 - \frac{k}{N}\Bigr)\rho^k\Bigr] = \frac{\sigma^2}{N}\Bigl[\frac{1 + \rho}{1 - \rho} - \frac{2\rho\,(1 - \rho^N)}{N\,(1 - \rho)^2}\Bigr] .
$$

**2. Asymptotic effective sample size.**

$$
\lim_{N \to \infty} \frac{N_{\mathrm{eff}}}{N} = \frac{1 - \rho}{1 + \rho} .
$$

**3. Finite-sample comparison.** If $0 < \rho < 1$ and $N \ge 2$, then $N_{\mathrm{eff}} < N$. For $N = 1$, $N_{\mathrm{eff}} = 1$ for every $\rho$. If $\rho = 0$, $N_{\mathrm{eff}} = N$. If $-1 < \rho < 0$, the limit ratio exceeds $1$.

**Proof.** (1) Expand $\operatorname{Var}(\sum_t X_t) = \sum_{s,t} \sigma^2 \rho^{|s - t|}$ and count the $N - k$ pairs at lag $k$. The closed form uses $\sum_{k=1}^{N-1}(1 - k/N)\rho^k = \rho/(1 - \rho) - \rho(1 - \rho^N)/(N(1 - \rho)^2)$, obtained by summing the arithmetic-geometric series (both sides vanish at $N = 1$); the denominator $1 - \rho$ is nonzero since $|\rho| < 1$. (2) The second term in the bracket is $O(1/N)$. (3) For $\rho > 0$ and $N \ge 2$ the lag sum is a nonempty sum of positive terms.

**Not a trend correction.** The effective size above concerns the mean only. For the least-squares slope of $X_1, \dots, X_N$ on time with an intercept, which requires $N \ge 2$ distinct times, the variance is $u^\top \Sigma u/(u^\top u)^2$, where $u$ is the vector of centered times and $\Sigma_{st} = \sigma^2 \rho^{|s - t|}$; this weighting differs from the constant weights of the mean, so substituting $N_{\mathrm{eff}}$ into a trend test is not justified by this theorem. The continuous-time analogue of this red noise is the [Hasselmann stochastic climate model](../../../atmosphere-and-climate/stochastic-climate-models/hasselmann-red-noise-power-spectrum.md).

## Depends on

- [Autocovariance of the causal AR(1) process](../../../../Probability/markov-chains/autoregressive-processes/autocovariance-of-a-causal-ar1-process.md)

## Proof depends on

- [Autocovariance of the causal AR(1) process](../../../../Probability/markov-chains/autoregressive-processes/autocovariance-of-a-causal-ar1-process.md)

## Sources

- H. von Storch and F. W. Zwiers, Statistical Analysis in Climate Research, Cambridge University Press (1999), Section 17.1, [DOI:10.1017/CBO9780511612336](https://doi.org/10.1017/CBO9780511612336)
- C. S. Bretherton, M. Widmann, V. P. Dymnikov, J. M. Wallace, and I. Bladé, The Effective Number of Spatial Degrees of Freedom of a Time-Varying Field, J. Climate 12 (1999), 1990–2009, [DOI:10.1175/1520-0442(1999)012<1990:TENOSD>2.0.CO;2](https://doi.org/10.1175/1520-0442%281999%29012%3C1990:TENOSD%3E2.0.CO;2)
