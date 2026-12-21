# Separate sales are optimal for comonotonic values

In [joint screening with known marginals](joint-screening-with-known-marginals.md), consider the monopoly application: $\Theta^g = [0, \bar\theta^g]$, $X^g = \{0, 1\}$ and $u^g(x^g, \theta^g) = \theta^g x^g$. Suppose each $\pi^g$ has a continuous positive density $f^g$ with distribution $F^g$, and for each $g$ there is $\theta^{\ast g}$ such that the virtual value $\theta^g - (1 - F^g(\theta^g))/f^g(\theta^g)$ is negative for $\theta^g < \theta^{\ast g}$ and positive for $\theta^g > \theta^{\ast g}$. Under the comonotonic joint distribution $\pi \in \Pi$, the distribution of $((F^1)^{-1}(V), \dots, (F^G)^{-1}(V))$ for $V$ uniform on $[0, 1]$, no mechanism of the joint environment earns more than $R^\ast$.

## Depends on

- [Screening environment](screening-environment.md): the environments $(\Theta^g, X^g, u^g)$ of the monopoly application
- [Mechanism of the joint environment](is-joint-mechanism.md): the mechanisms whose revenue is bounded
- [Joint distributions with given marginals](marginal-set.md): the set $\Pi$
- [Optimal revenue of a screening problem](optimal-revenue.md): the revenues $R^{\ast g}$, with $R^\ast = \sum_g R^{\ast g}$
- [Virtual valuation](../../../../GameTheory/mechanism-design/optimal-auctions-and-virtual-valuations/virtual-value.md): the virtual values $\theta^g - (1 - F^g(\theta^g))/f^g(\theta^g)$ whose sign the hypothesis fixes

## Proof depends on

None.

## Informally uses

- [Joint screening with known marginals](joint-screening-with-known-marginals.md): the source's proof ends by comparing its bound with the revenue of selling the goods separately

## Sources

- G. Carroll, "Robustness and separation in multidimensional screening", *Econometrica* 85(2) (2017), 453–488: Section 2.3 (the benchmark monopoly application) and Section 3, Proposition 3.1, with the proof in the Appendix. The source's proof rewrites profit as virtual surplus using the local downward incentive constraints.
