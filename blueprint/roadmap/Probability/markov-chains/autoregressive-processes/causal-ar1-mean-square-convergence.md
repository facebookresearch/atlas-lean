# Mean-square convergence of the causal AR(1) moving average

On a probability space, let $(\varepsilon_t)_{t\in\mathbb Z}$ be centered i.i.d. real random variables with common variance $0<\sigma^2<\infty$. Let $\phi\in\mathbb R$ with $|\phi|<1$ (including $\phi=0$ and negative $\phi$). Write $S_N(t)=\sum_{0\le j<N}\phi^j\varepsilon_{t-j}$ and let $X_t$ be the causal moving-average sum, taken as zero where the series is not summable. For every $t\in\mathbb Z$, $X_t$ is square-integrable and $S_N(t)\to X_t$ in $L^2$. In particular, this is the same limit, up to almost-sure equality, as the almost-sure sum.

## Depends on

- [Truncated moving-average sum](../../point-processes/causal-ar-1-moving-average-representation/ar1-mapartial.md)
- [Causal moving-average sum](../../point-processes/causal-ar-1-moving-average-representation/ar1-ma.md)

## Proof depends on

- [Causal moving-average representation of an AR(1) process](../../point-processes/causal-ar-1-moving-average-representation/ar1-ma-representation.md) for almost-sure summability.
- [Variance of the difference of two moving-average truncations](../../point-processes/causal-ar-1-moving-average-representation/ar1-ma-partial-sub-variance.md) for the finite tail variance.

## Proof sketch

The differences $S_M(t)-S_N(t)$ are centered, so their squared $L^2$ norms equal their variances. For $M\ge N$ these are $\sigma^2\sum_{j=N}^{M-1}\phi^{2j}$, bounded by the tail of a convergent geometric series. Completeness gives an $L^2$ limit. Both $L^2$ convergence and the existing almost-sure convergence to $X_t$ imply convergence in probability. Uniqueness of the limit in probability identifies the two limits almost surely.

## Sources

- Peter J. Brockwell and Richard A. Davis, [*Introduction to Time Series and Forecasting*](https://www.cmat.edu.uy/~mordecki/digital-library/60-Probability-Theory-and-Stochastic-Processes/Brockwell%20Davis%20Introduction%20to%20Time%20Series%20and%20Forecasting%202002/03_45-82.pdf), 2nd ed., Springer, 2002, Chapter 2, §2.2, Definition 2.2.1 and Remark 1 (p. 51) for the almost-sure and mean-square limits, and Example 2.2.1, equation (2.2.9) (p. 53) for the causal geometric coefficients.
