# Negative binomial and Gamma laws of a CMJ population with immigration

**Splitting trees.** In a homogeneous binary Crump–Mode–Jagers (CMJ) process, individuals have i.i.d. lifetimes with law $P_V$, a probability measure on $[0,\infty]$ with $P_V\{0\} = 0$ and $P_V\{\infty\} = 0$, and give birth to single children at constant rate $b > 0$ during life. Write $\Lambda = b\,P_V$ for the lifespan measure, and assume supercriticality in the form $\int r\,\Lambda(dr) > 1$, a lower Lebesgue integral, so that lifetime laws with infinite mean are included. Let

$$\psi(\lambda) = \lambda - \int_{(0,\infty)}(1 - e^{-\lambda r})\,\Lambda(dr), \qquad \lambda \ge 0.$$

Assume that $\psi$ has a unique positive root $\eta$, the Malthusian parameter, that $\eta < b$, and that $c := \psi'(\eta) > 0$. Let $W$ be a **scale function** of $\Lambda$: $W$ is continuous on $[0,\infty)$ and $\int_0^\infty e^{-\lambda x}W(x)\,dx = 1/\psi(\lambda)$ for every $\lambda > 0$ such that $\psi > 0$ on $[\lambda,\infty)$. Assume moreover that $W$ is nondecreasing on $[0,\infty)$ with $W \ge 1$ there.

**Immigration.** Immigrants arrive at the points of a Poisson process of rate $\theta > 0$, with i.i.d. exponential interarrival times, and each founds an independent copy of the CMJ population, independent of the arrivals. The trees also carry independent mutation data at a rate $\nu > 0$, which the population counts do not read.

**Hypotheses on a single family.** Assume that a single family goes extinct with probability $1 - \eta/b$, that on survival $e^{-\eta t}X(t)$ converges almost surely, where $X(t)$ is its size at time $t$, and that its limit $E$ satisfies $\mathbb P(E \in A,\ \text{survival}) = (\eta/b)\,\mathrm{Exp}(c)(A)$ for every measurable $A$. These are the source's Proposition 2.1(i), taken here as hypotheses.

Let $I(t)$ be the total number of individuals alive at time $t$, let $T^{(0)}, T^{(1)}, \dots$ be the birth dates of the surviving families (those whose population never dies out) in order of immigration, and let $E_i$ be the limit of the $i$-th surviving family. Indices start at $0$.

**Theorem.**

1. For each $t > 0$, $I(t)$ is negative binomial with parameters $1 - W(t)^{-1}$ and $\theta/b$:

$$\mathbb E\big[s^{I(t)}\big] = \left(\frac{W(t)^{-1}}{1 - s\,(1 - W(t)^{-1})}\right)^{\theta/b}, \qquad s \in [0,1].$$

2. Almost surely, the series below converges and

$$\lim_{t\to\infty} e^{-\eta t}I(t) = \sum_{i\ge0} e^{-\eta T^{(i)}}E_i =: I.$$

   Each $E_i$ has law $\mathrm{Exp}(c)$, the $E_i$ are independent of one another and of $(T^{(i)})_{i\ge0}$, and $I \sim \Gamma(\theta/b, c)$, with density $c^{\theta/b}x^{\theta/b-1}e^{-cx}/\Gamma(\theta/b)$ on $(0,\infty)$.

3. The birth dates of the surviving families, the arrivals thinned by survival, form a Poisson process of rate $\theta\eta/b$.

## Sources

- Mathieu Richard, "Limit theorems for supercritical age-dependent branching processes with neutral immigration", arXiv (2010). Section 2 (splitting trees, Proposition 2.1, Theorem 2.3), Sections 3–4 (spine decomposition, Lemmas 3.1–4.2). <https://doi.org/10.48550/arXiv.1007.5428>. Published version: Advances in Applied Probability 43(1) (2011), 276–300, <https://doi.org/10.1239/aap/1300198523>; locators above refer to the arXiv version.
