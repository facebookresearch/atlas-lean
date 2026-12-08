# Autocovariance of the causal AR(1) process at every integer lag

On a probability space, let $(\varepsilon_t)_{t\in\mathbb Z}$ be centered i.i.d. real random variables with common variance $0<\sigma^2<\infty$. Let $\phi\in\mathbb R$ with $|\phi|<1$, and write $X_t$ for the $L^2$ limit of $\sum_{0\le j<N}\phi^j\varepsilon_{t-j}$, represented almost surely by the causal moving-average sum. For every $t,h\in\mathbb Z$,

$$
\operatorname{Cov}(X_t,X_{t+h})=\frac{\sigma^2\phi^{|h|}}{1-\phi^2}.
$$

The exponent is the nonnegative integer $|h|$; the base is $\phi$, not $|\phi|$. As usual $\phi^0=1$, also at $\phi=0$.

## Depends on

- [Mean-square convergence of the causal AR(1) moving average](causal-ar1-mean-square-convergence.md) for the limit used in the statement.

## Proof depends on

- [Continuity of the second moment pairing in $L^2$](../../distributions/continuous/closure-of-gaussian-laws-under-l-limits/tendsto-integral-mul-of-tendsto-e-lp-nor.md) to pass to the limit in the product of truncations.
- [Causal moving-average representation of an AR(1) process](../../point-processes/causal-ar-1-moving-average-representation/ar1-ma-representation.md) for the mean-zero property of the limit.

## Proof sketch

For $h\ge0$, independence and centering leave only pairs with $t-j=t+h-k$, that is, $k=j+h$. For two truncations of the same length $N$, the remaining sum is $\sigma^2\sum_{0\le j<N-h}\phi^j\phi^{j+h}$, empty when $N\le h$. Continuity of the pairing and the geometric series give $\sigma^2\phi^h/(1-\phi^2)$, independent of $t$. For $h<0$, swap the arguments of covariance and use the nonnegative lag $-h$ at time $t+h$. This does not use strict stationarity.

At lag zero, the formula agrees with the variance of the [causal moving-average representation](../../point-processes/causal-ar-1-moving-average-representation/ar1-ma-representation.md). The [equal-variance AR(1) step](../../point-processes/stationary-ar-1-variance/stationary-ar1-variance.md) gives a separate lag-zero calculation under its one-step hypotheses, not a nonzero-lag formula.

## Sources

- Peter J. Brockwell and Richard A. Davis, [*Introduction to Time Series and Forecasting*](https://www.cmat.edu.uy/~mordecki/digital-library/60-Probability-Theory-and-Stochastic-Processes/Brockwell%20Davis%20Introduction%20to%20Time%20Series%20and%20Forecasting%202002/03_45-82.pdf), 2nd ed., Springer, 2002, Chapter 2: §2.2, Proposition 2.2.1, equation (2.2.5) (p. 52) and Example 2.2.1, equation (2.2.9) and the formula for $h\ge0$ (pp. 53–54); §2.1, evenness of the autocovariance (p. 47). The example uses white noise for the second-order formula and does not assert strict stationarity under that assumption.
