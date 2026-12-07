# Ewens' sampling formula under immigration

This page describes the species abundance counts, at a fixed time, of a neutral island community with immigration and general lifetimes, when one conditions on the total number of individuals alive at that time.

**Model.** Individuals have i.i.d. lifetimes with an arbitrary law $\Lambda/\lambda$ on $(0,\infty]$ (lifetime measure $\Lambda$ of mass $\lambda$) and, while alive, give birth at constant rate $\lambda$; offspring inherit the parent's species. Starting from an empty island, immigrants of entirely new species arrive at the times of a Poisson process of rate $\mu$. Let $I_t(k)$ be the number of species represented by exactly $k$ individuals at time $t$, let $I_t=\sum_kkI_t(k)=1\cdot I_t(1)+2\cdot I_t(2)+\cdots$ be the total population size at time $t$, and let $\gamma=\mu/\lambda$. Fix an integer $n\ge1$. Let $Y_1,Y_2,\dots$ be independent random variables, where for every integer $k\ge1$ the variable $Y_k$ is Poisson with mean $\gamma/k$. So $Y_1,Y_2,\dots,Y_n$ are the first $n$ of them: $Y_1$ has mean $\gamma$, $Y_2$ has mean $\gamma/2$, and $Y_n$ has mean $\gamma/n$. Write $\sum_{k=1}^nkY_k$ for the sum $1\cdot Y_1+2\cdot Y_2+\cdots+n\cdot Y_n$.

**Theorem.** Let $t>0$. Conditional on the total population size $I_t=\sum_kkI_t(k)=n$, the vector $(I_t(1),\dots,I_t(n))$ has the law of $(Y_1,\dots,Y_n)$ conditioned on $\sum_{k=1}^nkY_k=n$, i.e. the Ewens sampling formula with parameter $\gamma$; this law depends neither on $t$ nor on the lifetime distribution.

## Depends on

- [Ewens sampling formula](../../../../../population-genetics/allelic-diversity-and-sampling-formulas/ewens-sampling-formula-and-the-chinese-restauran/ewens-prob.md)
- [Fisher's log-series under immigration](fisher-s-log-series-under-immigration.md)

## Proof depends on

- [Fisher's log-series under immigration](fisher-s-log-series-under-immigration.md)

## Expansion

For independent Poisson counts with means $c\,\alpha^k/k$, conditioning on $\sum_kkX_k=n$ eliminates $\alpha$ (the conditional law is proportional to $\prod_k(c/k)^{x_k}/x_k!$), which yields Ewens' formula and the cancellation of $t$.

## Sources

- Amaury Lambert, "Species abundance distributions in neutral models with immigration or mutation and general lifetimes", arXiv (2010); Journal of Mathematical Biology 63 (2011). Section 4, Corollary 4.2. <https://doi.org/10.48550/arXiv.1009.0118>. Published version: Journal of Mathematical Biology 63(1) (2011), 57–72, <https://doi.org/10.1007/s00285-010-0361-9>; the locator refers to the arXiv version.
