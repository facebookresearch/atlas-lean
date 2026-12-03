# Aggregate effects of nominal rigidities

Consider a [production network with markups](../productivity-and-misallocation/production-network-with-markups.md) with [sticky prices as endogenous markups](sticky-prices-as-endogenous-markups.md) for a set $s$ of producers. Add a cash-in-advance constraint $P_Y Y = M$, with money supply $M$, so that $d\log w = d\log\Lambda + d\log M - d\log L$.

**Theorem.**

1. *(Proposition 8.)* To first order,

    $$d \log Y - \tilde\Lambda^{\top} d \log L = \tilde\lambda^{\top} d \log A - \tilde\lambda^{\top} e_s\, d \log \mu_s - \tilde\Lambda^{\top} d \log \Lambda,$$

    with $d\log\mu_s$ given by sticky prices as endogenous markups.

2. *(Proposition 6.)* With labor the only factor and utility $\log C - L^{1 + 1/\nu}/(1 + 1/\nu)$ with Frisch elasticity $\nu$,

    $$d \log Y = \tilde\lambda^{\top} d\log A - \tilde\lambda^{\top} e_s\, d\log\mu_s - \frac{1}{1 + \nu}\,\tilde\Lambda\, d \log \Lambda,$$

    with

    $$d \log \mu_s = (e_s^{\top}\tilde\Psi e_s)^{-1} e_s^{\top}\tilde\Psi\bigl(d\log A - \tilde\alpha\,(d\log M + \frac{1}{1+\nu}\, d\log \Lambda)\bigr).$$

    In a nested-CES economy, $d \log \Lambda$ is given by the markup and productivity systems of [factor shares after productivity and markup shocks](../productivity-and-misallocation/factor-shares-after-productivity-and-markup-shocks.md).

3. *(Proposition 7.)* If moreover $\nu = \infty$,

    $$d \log Y = \tilde\lambda^{\top}\bigl(I - e_s(e_s^{\top}\tilde\Psi e_s)^{-1} e_s^{\top}\tilde\Psi\bigr)\, d\log A + \tilde\lambda^{\top} e_s (e_s^{\top}\tilde\Psi e_s)^{-1} e_s^{\top}\mathbf 1\, d \log M.$$

## Depends on

- [Sticky prices as endogenous markups](sticky-prices-as-endogenous-markups.md)

## Proof depends on

- [Distortion-adjusted Solow residual](../productivity-and-misallocation/distortion-adjusted-solow-residual.md)
- [Factor shares after productivity and markup shocks](../productivity-and-misallocation/factor-shares-after-productivity-and-markup-shocks.md)

## Proof sketch

A proof must:

- apply the [distortion-adjusted Solow residual](../productivity-and-misallocation/distortion-adjusted-solow-residual.md) with the endogenous markups to get part 1;
- combine the labor-leisure condition $L^{1/\nu} = w/(P_c C)$ with the cash-in-advance constraint, to solve out $d\log L = \frac{\nu}{1+\nu}(\ldots)$ for part 2;
- for part 3, show that the factor-share term vanishes or cancels when $\nu = \infty$, and that $\tilde\alpha\, d\log M$ reduces to $\mathbf 1\, d\log M$ with a single factor.

The source also states the special case of industry-level flexible-price fractions $\delta_i$, which needs its own notation for $\delta$ and is not stated here.

## Sources

- D. R. Baqaee and E. Farhi, "Productivity and misallocation in general equilibrium", *The Quarterly Journal of Economics* 135(1):105–163, 2020, <https://doi.org/10.1093/qje/qjz030>: Appendix E (nominal rigidities), Propositions 6–8 and equations (63) and (70), after Pasten, Schoenle and Weber (2016) for Proposition 7. Locators are to NBER Working Paper 24007, revised October 2020. Pages 71–78.
