# GE elasticities in a multi-good roundabout economy

An economy has $N$ goods and one factor in fixed supply $L$. For each good $i$, fix $\omega_{il} \in (0, 1)$ and $\theta_i > 0$ with $\theta_i \ne 1$, and let $\rho_i = (\theta_i - 1)/\theta_i$.

- Good $i$ is produced from labor $l_i$ and from itself, $x_i$:

    $$\frac{y_i}{\bar y_i} = A_i\Bigl(\omega_{il}\Bigl(\frac{l_i}{\bar l_i}\Bigr)^{\rho_i} + (1 - \omega_{il})\Bigl(\frac{x_i}{\bar x_i}\Bigr)^{\rho_i}\Bigr)^{1/\rho_i}.$$

    The steady-state constants are $\bar l_i = L/N$ and $\bar x_i = (1 - \omega_{il})\bar y_i$.

- Consumption is $c_i = y_i - x_i$, and aggregate output is $Y = \prod_i c_i^{1/N}$.
- Labor is freely reallocated: $\sum_i l_i = L$.

Let $Y(A)$ be the maximum of $Y$ over all allocations, and use the [GE elasticities of substitution and the input-output multiplier](ge-elasticities-of-substitution-and-the-input-output-multiplier.md) of this function.

**Theorem.** For each $i$, let $J_i \ni 1$ be the open interval of the [roundabout economy](variable-input-output-multiplier-in-a-roundabout-economy.md) with parameters $\omega_{il}, \theta_i$, and let $\xi_i(A_i)$ be its input-output multiplier. For $A \in \prod_i J_i$:

1. the efficient allocation has $l_i = L/N$ for every $i$, and $\partial \log Y/\partial \log A_i = \xi_i(A_i)/N$;
2. $1 - \dfrac{1}{\rho_{ij}} = (\xi_i - 1)(\theta_i - 1)$ for every $j \ne i$, which at $A = (1, \dots, 1)$ is $(\theta_i - 1)\bigl(\frac{1}{\omega_{il}} - 1\bigr)$;

## Depends on

- [GE elasticities of substitution and the input-output multiplier](ge-elasticities-of-substitution-and-the-input-output-multiplier.md)

## Proof depends on

- [Variable input-output multiplier in a roundabout economy](variable-input-output-multiplier-in-a-roundabout-economy.md)

## Sources

- D. R. Baqaee and E. Farhi, "The macroeconomic impact of microeconomic shocks: beyond Hulten's theorem", *Econometrica* 87(4):1155–1203, 2019, <https://doi.org/10.3982/ECTA15202>: Appendix B (generalization of Section 3.2 to multiple goods) and Proposition 11. Locators are to NBER Working Paper 23145, revised September 2018, pp. 61–62.
