# GDP growth volatility in an islands economy

This page asks how volatile GDP growth is in an islands economy, where each firm grows by its own idiosyncratic shock and GDP is the sum of the firms' production, taking the firms' current sizes as given.

In an *islands economy*, firm $i = 1, \dots, N$ has production $S_{it} > 0$ in year $t$ and grows as $\frac{S_{i,t+1} - S_{it}}{S_{it}} = \sigma_i\varepsilon_{i,t+1}$. The shocks $\varepsilon_{i,t+1}$ are uncorrelated, with mean $0$ and variance $1$, and $\sigma_i \ge 0$ is the volatility of firm $i$. GDP is $Y_t = \sum_iS_{it}$, and GDP growth is $\frac{Y_{t+1} - Y_t}{Y_t}$.

**Theorem.** Conditional on the year-$t$ sizes, GDP growth has standard deviation

$$\sigma_{GDP} = \Bigl(\sum_{i=1}^N\sigma_i^2\Bigl(\frac{S_{it}}{Y_t}\Bigr)^2\Bigr)^{1/2}.$$

When all $\sigma_i = \sigma$, this is $\sigma_{GDP} = \sigma h$, where $h = \bigl(\sum_i(S_{it}/Y_t)^2\bigr)^{1/2}$ is the square root of the sales Herfindahl.

**Proof.** GDP growth is

$$\frac{Y_{t+1} - Y_t}{Y_t} = \sum_i\sigma_i\frac{S_{it}}{Y_t}\varepsilon_{i,t+1}.$$

The shocks are uncorrelated with unit variance, so the variance of this sum is $\sum_i\sigma_i^2(S_{it}/Y_t)^2$. $\qquad ∎$

## Depends on

None.

## Proof depends on

None.

## Sources

- X. Gabaix, "The granular origins of aggregate fluctuations", *Econometrica* 79(3):733–772, 2011, <https://doi.org/10.3982/ECTA8769>: Section 2.1, equations (1)–(5). Locators are to NBER Working Paper 15286 (August 2009); the published numbering was not checked.
