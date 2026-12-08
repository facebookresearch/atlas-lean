# Pareto limit of truncated productivity distributions

In the [imitation economy](imitation-economy-with-heterogeneous-firms.md) the productivity distribution evolves by truncation,
$F_t(z) = (F_0(z) - F_0(m_t))/(1 - F_0(m_t))$ on $[m_t, \infty)$, so the normalized distribution $\tilde F_t(\tilde z) = F_t(\tilde zm_t)$, $\tilde z \ge 1$, is

$$\tilde F_t(\tilde z) = 1 - \frac{1 - F_0(\tilde zm_t)}{1 - F_0(m_t)} .$$

Let $F_0$ be a distribution function with unbounded support and $\alpha > 1$.

1. If $F_0$ is a power law with tail parameter $\alpha$ in the source's sense, that is, $f_0(z) \propto L(z)z^{-\alpha-1}$ and $1 - F_0(z) \propto L(z)z^{-\alpha}$ for a slowly varying $L$ ($L(\lambda z)/L(z) \to 1$ as $z \to \infty$ for every $\lambda > 0$),
    then along any sequence $m_t \to \infty$, $\tilde F_t(\tilde z) \to 1 - \tilde z^{-\alpha}$ for every $\tilde z \ge 1$: the normalized distributions converge
    pointwise to the Pareto distribution with minimum $1$ and shape $\alpha$.

2. If $F_0$ has an asymptotically Pareto tail, $1 - F_0(z) \sim c\,z^{-\alpha}$ as $z \to \infty$ for some $c > 0$, then

    $$\lim_{m\to\infty}\frac{\mathbb{E}[z \mid z > m]}{m} = \frac{\alpha}{\alpha - 1} > 1 .$$

The source (Appendix F, Section E, for its Proposition 2) writes a "power law" initial density as $L(z)z^{-\alpha-1}$ with $L$ slowly varying, and
also gives the asymptotically Pareto tail as an alternative (its footnote 23). Part 1 applies its normalization (F8) to the distribution function; part 2 states the mean under the asymptotically Pareto tail. The claims of the source's
Proposition 2 built on these facts are discussed on
[growth stops with a bounded productivity distribution, and stationary no-search states](growth-stops-with-a-bounded-or-thin-tailed-productivity-distribution.md).

## Depends on

- [Imitation economy with heterogeneous firms](imitation-economy-with-heterogeneous-firms.md)

## Proof depends on

None.

## Sources

- J. Perla and C. Tonetti, "Equilibrium imitation and growth", *Journal of Political Economy* 122(1):52–76, 2014, <https://doi.org/10.1086/674362>:
    - Section II.F, Proposition 2 (copy p.15);
    - online Appendix F, Sections A–B (normalization, (F8)) and Section E with footnote 23 (copy pp.32–33, 37–38).
