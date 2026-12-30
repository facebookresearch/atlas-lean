# Zero-concentrated differential privacy

Let $\mathcal{D}$ be a set of datasets with a neighbouring relation, which may be any binary relation on $\mathcal{D}$. A mechanism $M$ maps each dataset $S \in \mathcal{D}$ to a probability measure $M(S)$ on a fixed measurable space, the law of its random output. For probability measures $P, Q$ and $\alpha \in (1, \infty)$ the [Rényi divergence](../../../../InformationTheory/information-inequalities/r-nyi-divergence/renyi-div.md) is $D_\alpha(P \| Q) = \frac{1}{\alpha - 1}\log \int \big(\frac{dP}{dQ}\big)^{\alpha} dQ$ (and $+\infty$ if $P \not\ll Q$). For $\rho \in \mathbb{R}$, a mechanism $M$ is **$\rho$-zero-concentrated differentially private** ($\rho$-zCDP) if $\rho \ge 0$ and

$$
D_\alpha\big(M(S) \,\|\, M(S')\big) \le \rho\,\alpha \quad \text{for all neighbouring } S, S' \text{ and all } \alpha \in (1, \infty).
$$

In other words, $\rho \ge 0$ and $M$ is [$(\alpha, \rho\alpha)$-Rényi differentially private](../../differential-privacy/renyi-differentially-private.md) at every order $\alpha > 1$. The bound is required for each ordered pair $(S, S')$ in the relation, so for a symmetric relation it holds in both directions.

Bun and Steinke take $\mathcal{D} = \mathcal{X}^n$, where two datasets are neighbours if they differ in exactly one entry, and define $\rho$-zCDP as the case $\xi = 0$ of $(\xi, \rho)$-zCDP.

## Remarks

The source's claims beyond the statement above. For datasets in $\mathcal{X}^n$ that are neighbours if they differ in exactly one entry, $\rho$-zCDP is equivalent to a condition on the privacy loss: [absolute continuity and a bound on its exponential moments](zero-concentrated-differentially-private-2.md). Unlike approximate [differential privacy](../../differential-privacy/differentially-private.md), zCDP has no additive failure probability; it lies strictly between [pure](pure-dp-implies-zcdp.md) and [approximate](zcdp-to-approximate-dp.md) differential privacy.

## Sources

- M. Bun, T. Steinke, "Concentrated Differential Privacy: Simplifications, Extensions, and Lower Bounds", TCC (2016), arXiv:1605.02065, Definitions 1.1, 1.2 and 2.1.
