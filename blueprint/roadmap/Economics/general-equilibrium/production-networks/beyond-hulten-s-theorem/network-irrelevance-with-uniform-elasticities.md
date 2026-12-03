# Network irrelevance with uniform elasticities

Consider a [nested-CES economy in standard form](nested-ces-economy-in-standard-form.md) with a single factor and a uniform elasticity of substitution, $\theta_k = \theta$ for every producer $k$. Suppose the shocked producers $i \in I$ are factor-augmenting: each uses only the factor, $\Omega_{ij} = 0$ for every good $j$. Let $\lambda_i$ be their steady-state sales shares.

**Theorem.** As a function of the technologies $(A_i)_{i \in I}$, with all other technologies at their steady-state value $1$,

$$\frac{Y}{\bar Y} = \Bigl(\sum_{i \in I} \lambda_i\, A_i^{\theta - 1}\Bigr)^{\frac{1}{\theta - 1}}.$$

Consequently, at the steady state, for $i, j \in I$,

$$\frac{\partial^2 \log Y}{\partial \log A_j\, \partial \log A_i} = (\theta - 1)\, \lambda_i \bigl(\mathbf 1(i = j) - \lambda_j\bigr).$$

The second statement follows from the first by the [log curvature of a CES aggregate of productivities](log-curvature-of-a-ces-aggregate-of-productivities.md), with $\eta = \theta - 1$, once $\sum_{i \in I} \lambda_i = 1$ is shown. The network enters only through the sales shares.

## Depends on

- [Nested-CES economy in standard form](nested-ces-economy-in-standard-form.md)

## Proof depends on

- [Log curvature of a CES aggregate of productivities](log-curvature-of-a-ces-aggregate-of-productivities.md)

## Proof sketch

A proof must write out:

- the dual price system with the wage as numeraire: with a common $\theta$, the powers $q_k = (p_k/\bar p_k)^{1-\theta}$ satisfy a linear system $q_k = A_k^{\theta-1} \sum_l \Omega_{kl}\, q_l$, with steady-state input shares as coefficients, including the role of the normalizing constants;
- the solution for final demand, $q_0$, as a linear combination of the $A_i^{\theta - 1}$, $i \in I$, and of the unshocked factor paths; the identification of the coefficients with the sales shares $\lambda_i$; and the condition under which they sum to $1$ (every unit of the factor is used by a shocked producer, or the formula is restricted accordingly);
- the conversion from $p_0$ to aggregate output $Y$.

## Sources

- D. R. Baqaee and E. Farhi, "The macroeconomic impact of microeconomic shocks: beyond Hulten's theorem", *Econometrica* 87(4):1155–1203, 2019, <https://doi.org/10.3982/ECTA15202>: Section 4.1, Corollary 1 (network irrelevance) and footnotes 30 and 32. Locators are to NBER Working Paper 23145, revised September 2018, pp. 26–27.
