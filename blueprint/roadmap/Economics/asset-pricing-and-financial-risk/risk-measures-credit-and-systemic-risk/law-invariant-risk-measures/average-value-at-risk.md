# Average value at risk

Let $(\Omega, \mathcal{F}, P)$ be an atomless probability space and $X$ a random variable on it, read as the discounted net worth of a position. For $\lambda \in (0, 1)$ the *value at risk* of $X$ at level $\lambda$ is

$$
\mathrm{VaR}_\lambda(X) = \inf\{ m \in \mathbb{R} : P[X + m < 0] \le \lambda \} = -q_X^+(\lambda),
$$

where $q_X^+(\lambda) = \sup\{ c \in \mathbb{R} : P[X < c] \le \lambda \}$ is the upper $\lambda$-quantile of $X$. For $\lambda \in (0, 1]$ and $X \in L^\infty(\Omega, \mathcal{F}, P)$, the *average value at risk* at level $\lambda$ is

$$
\mathrm{AVaR}_\lambda(X) = \frac{1}{\lambda} \int_0^\lambda \mathrm{VaR}_\alpha(X) \, d\alpha .
$$

It is also called conditional value at risk, tail value at risk or expected shortfall. Value at risk is a positively homogeneous [monetary risk measure](../monetary-risk-measures/monetary-and-convex-risk-measures.md) on all finite random variables. The finite-sample case of these notions is under [Value at risk at level α](../../part-02/value-at-risk/value-at-risk.md) and [Expected shortfall as an integral of quantiles](../../part-01/expected-shortfall/quantile-expected-shortfall.md); there the loss $-X$ is the variable and the level is $1 - \lambda$.

## Depends on

- [Quantile function of a real measure](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md): the quantile function used in the definitions.
- [Monetary and convex risk measures](../monetary-risk-measures/monetary-and-convex-risk-measures.md): monetary risk measures.

## Proof depends on

- [Quantile function of a real measure](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md): the quantile formula for value at risk, from which monotonicity, cash invariance and positive homogeneity follow.

## Sources

- H. Föllmer and S. Weber, “The axiomatic approach to risk measures for capital determination”, *Annual Review of Financial Economics* 7 (2015), 301–337, <https://doi.org/10.1146/annurev-financial-111914-042031>; authors’ copy of 5 January 2015: <https://www.math.hu-berlin.de/~foellmer/papers/FW_2015_01_05.pdf>, Section 2.3 (definition (5) of value at risk, its failure of subadditivity) and Section 4.1 (definition (15) of average value at risk).
- H. Föllmer and A. Schied, “Convex and coherent risk measures”, survey written for the *Encyclopedia of Quantitative Finance*, authors’ copy of 8 October 2008: <https://www2.mathematik.hu-berlin.de/~foellmer/papers/CCRM.pdf>, Section 2 (value at risk and the definition (2.1) of average value at risk).
- C. Acerbi and D. Tasche, “On the coherence of expected shortfall”, *Journal of Banking & Finance* 26(7) (2002), 1487–1503, <https://doi.org/10.1016/S0378-4266(02)00283-2>.
