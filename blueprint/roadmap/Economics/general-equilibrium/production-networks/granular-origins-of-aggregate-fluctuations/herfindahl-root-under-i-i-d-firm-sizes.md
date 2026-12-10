# Herfindahl root under i.i.d. firm sizes

This page asks how the square root of the sales Herfindahl of $N$ firms behaves as $N$ grows when firm sizes are drawn independently from one distribution, and what that implies for GDP volatility in an islands economy with a common firm volatility.

In an *islands economy*, firm $i = 1, \dots, N$ has production $S_{it} > 0$ in year $t$ and grows as $\frac{S_{i,t+1} - S_{it}}{S_{it}} = \sigma_i\varepsilon_{i,t+1}$. The shocks $\varepsilon_{i,t+1}$ are uncorrelated, with mean $0$ and variance $1$, and $\sigma_i \ge 0$. GDP is $Y_t = \sum_iS_{it}$. Write $\sigma_{GDP}$ for the standard deviation of GDP growth $\frac{Y_{t+1} - Y_t}{Y_t}$ conditional on the year-$t$ sizes. With a common volatility $\sigma_i = \sigma \ge 0$, $\sigma_{GDP} = \sigma h$, where $h = \bigl(\sum_i(S_{it}/Y_t)^2\bigr)^{1/2}$ is the square root of the sales Herfindahl.

For sizes $S_1, S_2, \dots$, the *Herfindahl root of the first $N$* is

$$h_N = \Bigl(\sum_{i\le N}\Bigl(\frac{S_i}{\sum_{j\le N}S_j}\Bigr)^2\Bigr)^{1/2} = \frac{\bigl(\sum_{i\le N}S_i^2\bigr)^{1/2}}{\sum_{i\le N}S_i},$$

that is, $h$ for the islands economy of the first $N$ firms with year-$t$ sizes $S_{it} = S_i$. When the $S_i$ are i.i.d. with the distribution of $S$, $E[S]$ and $E[S^2]$ are the mean and the second moment of that distribution. For a constant $c$, $\sigma_{GDP} \sim c\,\frac{\sigma}{\sqrt N}$ means $\sqrt N\,\sigma_{GDP} \to c\,\sigma$ as $N \to \infty$.

**Theorem.** Let the sizes $S_1, S_2, \dots$ be i.i.d., positive, with $E[S^2] < \infty$, and let $h_N$ be the Herfindahl root of the first $N$. Then, almost surely,

$$\sqrt N\,h_N \to \frac{E[S^2]^{1/2}}{E[S]},$$

so that with a common volatility $\sigma$, $\sigma_{GDP} \sim \frac{E[S^2]^{1/2}}{E[S]}\frac{\sigma}{\sqrt N}$.

**Proof.** $E[S] \le E[S^2]^{1/2} < \infty$ and $E[S] > 0$. By the strong law of large numbers, $\frac1N\sum_{i\le N}S_i^2 \to E[S^2]$ and $\frac1N\sum_{i\le N}S_i \to E[S]$ almost surely. Then

$$\sqrt N\,h_N = \frac{\bigl(\frac1N\sum_iS_i^2\bigr)^{1/2}}{\frac1N\sum_iS_i} \to \frac{E[S^2]^{1/2}}{E[S]}.$$

Since $\sigma_{GDP} = \sigma h_N$ with $\sigma \ge 0$, $\sqrt N\,\sigma_{GDP} = \sigma\sqrt N\,h_N \to \frac{E[S^2]^{1/2}}{E[S]}\,\sigma$ almost surely. $\qquad ∎$

## Depends on

- [GDP growth volatility in an islands economy](gdp-growth-volatility-in-an-islands-economy.md)

## Proof depends on

- [GDP growth volatility in an islands economy](gdp-growth-volatility-in-an-islands-economy.md)

## Sources

- X. Gabaix, "The granular origins of aggregate fluctuations", *Econometrica* 79(3):733–772, 2011, <https://doi.org/10.3982/ECTA8769>: Section 2.2, Proposition 1, equation (6). Locators are to NBER Working Paper 15286 (August 2009); the published numbering was not checked.
