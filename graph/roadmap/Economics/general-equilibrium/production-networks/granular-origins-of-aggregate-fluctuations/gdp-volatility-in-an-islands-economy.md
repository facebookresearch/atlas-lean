# GDP volatility in an islands economy

In an *islands economy*, firm $i = 1, \dots, N$ has production $S_{it} > 0$ in year $t$ and grows as $\frac{S_{i,t+1} - S_{it}}{S_{it}} = \sigma_i\varepsilon_{i,t+1}$. The shocks $\varepsilon_{i,t+1}$ are uncorrelated, with mean $0$ and variance $1$, and $\sigma_i \ge 0$. GDP is $Y_t = \sum_iS_{it}$.

**Theorem.**

1. Conditional on the year-$t$ sizes, GDP growth has standard deviation

    $$\sigma_{GDP} = \Bigl(\sum_{i=1}^N\sigma_i^2\Bigl(\frac{S_{it}}{Y_t}\Bigr)^2\Bigr)^{1/2}.$$

    When all $\sigma_i = \sigma$, this is $\sigma_{GDP} = \sigma h$, where $h = \bigl(\sum_i(S_{it}/Y_t)^2\bigr)^{1/2}$ is the square root of the sales Herfindahl.

2. Let the sizes $S_1, S_2, \dots$ be i.i.d., positive, with $E[S^2] < \infty$, and let $h_N$ be the Herfindahl root of the first $N$. Then, almost surely,

    $$\sqrt N\,h_N \to \frac{E[S^2]^{1/2}}{E[S]},$$

    so that with a common volatility $\sigma$, $\sigma_{GDP} \sim \frac{E[S^2]^{1/2}}{E[S]}\frac{\sigma}{\sqrt N}$.

**Proof.**

1. GDP growth is

    $$\frac{Y_{t+1} - Y_t}{Y_t} = \sum_i\sigma_i\frac{S_{it}}{Y_t}\varepsilon_{i,t+1}.$$

    The shocks are uncorrelated with unit variance, so the variance of this sum is $\sum_i\sigma_i^2(S_{it}/Y_t)^2$.

2. $E[S] \le E[S^2]^{1/2} < \infty$ and $E[S] > 0$. By the strong law of large numbers, $\frac1N\sum_{i\le N}S_i^2 \to E[S^2]$ and $\frac1N\sum_{i\le N}S_i \to E[S]$ almost surely. Then

    $$\sqrt N\,h_N = \frac{\bigl(\frac1N\sum_iS_i^2\bigr)^{1/2}}{\frac1N\sum_iS_i} \to \frac{E[S^2]^{1/2}}{E[S]}. \qquad ∎$$

## Depends on

None.

## Proof depends on

None.

## Sources

- X. Gabaix, "The granular origins of aggregate fluctuations", *Econometrica* 79(3):733–772, 2011, <https://doi.org/10.3982/ECTA8769>: Section 2.1, equations (1)–(5), and Section 2.2, Proposition 1 with equation (6). Locators are to NBER Working Paper 15286 (August 2009), with page numbers as printed; the published numbering was not checked. Pages 6–7.
