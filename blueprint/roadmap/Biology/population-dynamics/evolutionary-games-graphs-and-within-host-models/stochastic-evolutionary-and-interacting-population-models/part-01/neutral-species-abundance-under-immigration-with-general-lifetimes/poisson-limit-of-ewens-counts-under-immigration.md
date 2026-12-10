# Poisson limit of Ewens counts under immigration

This page concerns a neutral island community with immigration and general lifetimes, conditioned on its total size. It asks how the number of species with a given small abundance behaves as the total size grows.

**Model.** Individuals have i.i.d. lifetimes with an arbitrary law $\Lambda/\lambda$ on $(0,\infty]$ (lifetime measure $\Lambda$ of mass $\lambda$) and, while alive, give birth at constant rate $\lambda$; offspring inherit the parent's species. Starting from an empty island, immigrants of entirely new species arrive at the times of a Poisson process of rate $\mu$. Let $I_t(k)$ be the number of species represented by exactly $k$ individuals at time $t$, let $I_t=\sum_kkI_t(k)$ be the total population size at time $t$, and let $\gamma=\mu/\lambda$. For an integer $n\ge1$, write $I_n(k)$ for $I_t(k)$ under the conditional law given $I_t=n$; by [Ewens' sampling formula under immigration](ewens-sampling-formula-under-immigration.md) this law does not depend on $t$.

**Theorem.** For every integer $k\ge1$, as $n\to\infty$, $I_n(k)$ converges in law to a Poisson variable with mean $\gamma/k$.

## Depends on

- [Ewens sampling formula](../../../../../population-genetics/allelic-diversity-and-sampling-formulas/ewens-sampling-formula-and-the-chinese-restauran/ewens-prob.md)
- [Ewens' sampling formula under immigration](ewens-sampling-formula-under-immigration.md)

## Proof depends on

- [Ewens sampling formula](../../../../../population-genetics/allelic-diversity-and-sampling-formulas/ewens-sampling-formula-and-the-chinese-restauran/ewens-prob.md)
- [Ewens' sampling formula under immigration](ewens-sampling-formula-under-immigration.md)

## Sources

- Amaury Lambert, "Species abundance distributions in neutral models with immigration or mutation and general lifetimes", arXiv (2010); Journal of Mathematical Biology 63 (2011). Section 2 (Statements of results and Fisher's logarithmic series), where it is stated as a known result on Ewens' sampling formula. <https://doi.org/10.48550/arXiv.1009.0118>. Published version: Journal of Mathematical Biology 63(1) (2011), 57–72, <https://doi.org/10.1007/s00285-010-0361-9>; the locator refers to the arXiv version.
