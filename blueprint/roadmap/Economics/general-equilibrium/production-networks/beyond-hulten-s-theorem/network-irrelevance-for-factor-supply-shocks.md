# Network irrelevance for factor supply shocks

Consider a [nested-CES economy in standard form](nested-ces-economy-in-standard-form.md) with a uniform elasticity of substitution, $\theta_k = \theta$ for every producer $k$, and shocks $A_f$ to the supplies of the factors $f$. Let $\Lambda_f$ be the steady-state factor income shares in GDP.

**Theorem.** As a function of the factor supplies,

$$\frac{Y}{\bar Y} = \Bigl(\sum_{f} \Lambda_f\, A_f^{\frac{\theta - 1}{\theta}}\Bigr)^{\frac{\theta}{\theta - 1}}.$$

Consequently, at the steady state,

$$\frac{\partial^2 \log Y}{\partial \log A_g\, \partial \log A_f} = \Bigl(1 - \frac{1}{\theta}\Bigr)\, \Lambda_f \bigl(\mathbf 1(g = f) - \Lambda_g\bigr).$$

The second statement follows from the first by the [log curvature of a CES aggregate of productivities](log-curvature-of-a-ces-aggregate-of-productivities.md), with $\eta = (\theta - 1)/\theta$, since $\sum_f \Lambda_f = 1$.

## Depends on

- [Nested-CES economy in standard form](nested-ces-economy-in-standard-form.md)

## Proof depends on

- [Log curvature of a CES aggregate of productivities](log-curvature-of-a-ces-aggregate-of-productivities.md)

## Proof sketch

A proof must derive the closed form from the standard form with a common $\theta$: that the economy aggregates to a single CES function of the factor supplies with steady-state factor shares as weights. This uses the nesting of CES aggregators with a common elasticity and constant returns, together with the factor-market clearing conditions.

## Sources

- D. R. Baqaee and E. Farhi, "The macroeconomic impact of microeconomic shocks: beyond Hulten's theorem", *Econometrica* 87(4):1155–1203, 2019, <https://doi.org/10.3982/ECTA15202>: Section 4.2, Corollary 2 (network irrelevance) and equation (17). Locators are to NBER Working Paper 23145, revised September 2018, p. 34.
