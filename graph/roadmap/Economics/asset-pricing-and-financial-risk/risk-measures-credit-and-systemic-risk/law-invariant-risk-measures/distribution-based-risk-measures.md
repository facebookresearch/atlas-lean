# Distribution-based risk measures

Let $(\Omega, \mathcal{F}, P)$ be an atomless probability space and let $\mathcal{X}$ be a linear space of random variables on it containing the constants, such as $L^\infty(\Omega, \mathcal{F}, P)$ or $L^1(\Omega, \mathcal{F}, P)$. A [monetary risk measure](../monetary-risk-measures/monetary-and-convex-risk-measures.md) $\rho$ on $\mathcal{X}$ is *distribution-based*, or *law-invariant*, if $\rho(X) = \rho(Y)$ whenever $X, Y \in \mathcal{X}$ have the same distribution under $P$.

Write $\mu_X$ for the distribution of $X$ under $P$ and $\mathcal{M}(\mathcal{X}) = \{ \mu_X : X \in \mathcal{X} \}$, the set of *lotteries* of $\mathcal{X}$. A distribution-based risk measure is identified with the functional $R$ on $\mathcal{M}(\mathcal{X})$ given by $R(\mu_X) = \rho(X)$.

Value at risk and [average value at risk](average-value-at-risk.md) are distribution-based, since they are defined through quantiles of the distribution of the position.

## Depends on

- [Monetary and convex risk measures](../monetary-risk-measures/monetary-and-convex-risk-measures.md): monetary risk measures.
- [Average value at risk](average-value-at-risk.md): value at risk and average value at risk, the examples.

## Proof depends on

- [Quantile function of a real measure](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md): the quantile of a position depends only on its distribution, so value at risk and average value at risk are distribution-based.

## Sources

- H. Föllmer and S. Weber, “The axiomatic approach to risk measures for capital determination”, *Annual Review of Financial Economics* 7 (2015), 301–337, <https://doi.org/10.1146/annurev-financial-111914-042031>; authors’ copy of 5 January 2015: <https://www.math.hu-berlin.de/~foellmer/papers/FW_2015_01_05.pdf>, Section 7 (Definition 7.1 and the examples after it) and Section 7.4 (lotteries and the functional $R$).
