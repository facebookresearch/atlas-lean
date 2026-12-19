# Zero-concentrated differential privacy

Let the dataset set carry any directed neighbouring relation, not assumed symmetric, and let $M$ assign to each dataset a probability law on a fixed measurable output space. The definition applies to ordered pairs in the relation; in the source, datasets are elements of $\mathcal{X}^n$ and two datasets are neighbours if they differ in exactly one entry. For probability laws $P,Q$ on that space and $\alpha \in (1, \infty)$ the Rényi divergence is $D_\alpha(P \| Q) = \frac{1}{\alpha - 1}\log \int \big(\frac{dP}{dQ}\big)^{\alpha} dQ$, with natural logarithm and a nonnegative extended integral. The divergence is $+\infty$ if $P\not\ll Q$ or if the integral is infinite. For $\rho \ge 0$, a mechanism $M$ is **$\rho$-zero-concentrated differentially private** ($\rho$-zCDP) if

$$
D_\alpha\big(M(S) \,\|\, M(S')\big) \le \rho\,\alpha \quad \text{for all ordered neighbouring pairs } (S, S') \text{ and all } \alpha \in (1, \infty).
$$

The [privacy-loss characterization](zero-concentrated-differentially-private-2.md) applies to the one-entry neighbouring relation: the equivalent conditions are $\rho\ge0$ and, for every ordered neighbouring pair $(S,S')$, $M(S)\ll M(S')$ together with the following bound. The privacy loss random variable $Z = \log\frac{dM(S)}{dM(S')}(Y)$, $Y \sim M(S)$, satisfies $\mathbb{E}[e^{(\alpha - 1)Z}] \le e^{(\alpha - 1)\alpha\rho}$ for all $\alpha>1$, where the expectation is a nonnegative extended integral. This is the moment bound of a Gaussian with mean $\rho$ and variance $2\rho$ on that one-sided range; it asserts no bound for negative moment parameters. Unlike approximate [differential privacy](../../differential-privacy/differentially-private.md), zCDP has no additive failure probability.

## Related topics

- [Pure differential privacy implies zCDP with half the squared parameter](pure-dp-implies-zcdp.md): for the usual one-entry neighbours, every $\varepsilon$-differentially private mechanism is $\varepsilon^2/2$-zCDP, and for $\rho > 0$, $\rho$-zCDP does not imply pure differential privacy.
- [Conversion from zCDP to approximate differential privacy](zcdp-to-approximate-dp.md): for the usual one-entry neighbours and $\rho>0$, a $\rho$-zCDP mechanism is $(\rho + 2\sqrt{\rho \log(1/\delta)}, \delta)$-differentially private for every $0 < \delta < 1$.

## Sources

- M. Bun, T. Steinke, "Concentrated Differential Privacy: Simplifications, Extensions, and Lower Bounds", TCC (2016), arXiv:1605.02065, Definitions 1.1, 1.2 and 2.1.
