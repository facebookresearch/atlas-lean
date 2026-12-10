# Atkeson–Burstein markups and imperfect pass-through

Consider a [production network with markups](production-network-with-markups.md) with one factor, labor, and many ex-ante identical industries $I$.

- In each industry, producers $i \in I$ produce linearly from labor with productivity $A_i$. Their outputs are combined by a CES aggregator with elasticity $\theta_1 > 1$, and industries by a Cobb–Douglas final aggregator.
- Producers compete in quantities, taking the others' quantities, the wage and the final-good price as given.
- Each industry has one large producer $k$ with relative sales share $r = \lambda_k/\lambda_{I(k)} \in (0, 1)$, and a continuum of atomistic producers.

**Theorem.** Markups satisfy

$$\frac{1}{\mu_i} = \Bigl(1 - \frac{\lambda_i}{\lambda_{I(i)}}\Bigr)\Bigl(1 - \frac{1}{\theta_1}\Bigr).$$

In response to a shock to $A_k$, only $\mu_k$ among the markups changes, and

$$\frac{d \log \mu_k}{d \log \lambda_k} = \frac{r}{1 - r}, \qquad \frac{d \log \lambda_k}{d \log A_k} = (\theta_1 - 1)(1 - r)\Bigl(1 - \frac{d \log \mu_k}{d \log A_k}\Bigr),$$

so that

$$\frac{d \log \mu_k}{d \log A_k} = \frac{r(\theta_1 - 1)}{1 + r(\theta_1 - 1)} > 0.$$

## Depends on

- [Production network with markups](production-network-with-markups.md)

## Proof depends on

- [Factor shares after productivity and markup shocks](factor-shares-after-productivity-and-markup-shocks.md)
- [Endogenous productivities and wedges](endogenous-productivities-and-wedges.md)

## Proof sketch

A proof must:

- derive the markup rule from each producer's first-order condition in the quantity game, given CES within the industry and Cobb–Douglas across industries;
- show that the industry sales share $\lambda_{I(k)}$ is fixed by the Cobb–Douglas weight, and that atomistic producers have constant markups $\theta_1/(\theta_1 - 1)$. Differentiating the markup rule with $\lambda_{I(k)}$ fixed then gives $d\log\mu_k = \frac{r}{1-r}\, d\log\lambda_k$;
- derive the sales-share response from the propagation formulas of [factor shares after productivity and markup shocks](factor-shares-after-productivity-and-markup-shocks.md), applied to producer $k$'s sales share rather than to factor shares.

The last display is then algebra: substituting the first relation into the second gives $d\log\mu_k\,(1 + r(\theta_1 - 1)) = r(\theta_1 - 1)\, d\log A_k$. The resulting output response follows from [endogenous productivities and wedges](endogenous-productivities-and-wedges.md) with $Z = \log A_k$.

## Sources

- D. R. Baqaee and E. Farhi, "Productivity and misallocation in general equilibrium", *The Quarterly Journal of Economics* 135(1):105–163, 2020, <https://doi.org/10.1093/qje/qjz030>: Appendix G (endogenous markups in a simple example), equations (78)–(80), after Atkeson and Burstein (2008). Locators are to NBER Working Paper 24007, revised October 2020. Pages 80–81.
