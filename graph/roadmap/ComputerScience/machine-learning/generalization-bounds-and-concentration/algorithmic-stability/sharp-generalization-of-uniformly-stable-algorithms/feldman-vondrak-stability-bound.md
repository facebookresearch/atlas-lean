# Feldman–Vondrák high-probability bound for uniformly stable algorithms

There is a universal constant $C > 0$ with the following property. Let $\mathcal Z$ be a measurable space of examples, $H$ a set of predictors, $n \ge 1$, $D$ a probability law on $\mathcal Z$, $A$ an algorithm from samples of size $n$ to $H$, and $\ell\colon H \times \mathcal Z \to \mathbb R$ a loss with $\ell(A_S, z) \in [0, 1]$ for every sample $S$ and example $z$, and with $(S, z) \mapsto \ell(A_S, z)$ jointly measurable. If $A$ is [$\gamma$-uniformly stable](../is-uniformly-stable.md), $\gamma \ge 0$, then for every $\delta \in (0, 1)$, with probability at least $1 - \delta$ over an i.i.d. sample $S \sim D^n$,

$$
\big|R(A_S) - R_{\mathrm{emp}}(A_S)\big| \le C\left(\gamma\log(n)\log\frac{en}{\delta} + \sqrt{\frac{\log(e/\delta)}{n}}\right),
$$

where $R$ is the [expected risk](../../risk.md) and $R_{\mathrm{emp}}$ the [empirical risk](../../empirical-risk.md) on $S$. The constant does not depend on the spaces, $n$, $D$, $\ell$, $A$, $\gamma$ or $\delta$.

Logarithms of the confidence parameter follow the convention of Bousquet, Klochkov and Zhivotovskiy (§2.1), which floors them at $1$: $\log(e/\delta) = 1 + \log(1/\delta)$ and $\log(en/\delta) = 1 + \log(n/\delta)$. The algorithm is represented by its deterministic loss profile; for an internally randomized algorithm this can be its expected loss over the internal randomness.

## Related topics

- [Uniform stability implies high-probability generalization](../uniform-stability-implies-high-probability-generalization.md): the earlier Bousquet–Elisseeff bound, whose deviation term $(4m\beta + M)\sqrt{\ln(1/\delta)/(2m)}$ grows like $\beta\sqrt m$ in the stability parameter $\beta$.
- [High-probability generalization of uniformly stable algorithms with a single logarithmic factor](uniform-stability-sharp-high-probability-bound.md): the later bound of Bousquet, Klochkov and Zhivotovskiy, which removes one logarithmic factor.

## Sources

- V. Feldman, J. Vondrak, "High Probability Generalization Bounds for Uniformly Stable Algorithms with Nearly Optimal Rate", COLT (2019), arXiv:1902.10710, Theorem 1.1. Its display writes the ordinary logarithms $\log(n/\delta)$ and $\log(1/\delta)$; the closing estimate of its proof (Section 3, after Theorems 3.6 and 3.7) keeps $\ln(5n^3/\delta)$ and $\ln(4/\delta)$, which gives the rate above for every $\delta \in (0,1)$ up to a universal constant.
- V. Feldman, J. Vondrak, "Generalization Bounds for Uniformly Stable Algorithms", NeurIPS (2018), arXiv:1812.09859.
- O. Bousquet, A. Elisseeff, "Stability and Generalization", Journal of Machine Learning Research 2 (2002).
- O. Bousquet, Y. Klochkov, N. Zhivotovskiy, "Sharper Bounds for Uniformly Stable Algorithms", COLT 2020, Section 2.1 (the confidence-logarithm convention).
