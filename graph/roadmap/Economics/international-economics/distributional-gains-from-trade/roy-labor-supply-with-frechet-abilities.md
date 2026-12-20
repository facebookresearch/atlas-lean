# Sectoral labor supply with Fréchet abilities

In the [multi-sector Ricardian trade model with Roy labor supply](ricardian-roy-trade-model.md), fix a country $i$, a group $g$ and wages $w_{is} > 0$, and put

$$\Phi_{ig} = \bigl(\sum_k A_{igk} w_{ik}^{\kappa_{ig}}\bigr)^{1/\kappa_{ig}}$$

and $\xi_{ig} = \Gamma(1 - 1/\kappa_{ig})$.

**Theorem.**

1. The share of workers of group $ig$ who choose sector $s$ is $\pi_{igs} = A_{igs} w_{is}^{\kappa_{ig}}/\Phi_{ig}^{\kappa_{ig}}$.
2. The efficiency units they supply are $Z_{igs} = \xi_{ig} \Phi_{ig} \pi_{igs} L_{ig}/w_{is}$.
3. Consequently expected income per worker, $w_{is} Z_{igs}/(\pi_{igs} L_{ig}) = \xi_{ig} \Phi_{ig}$, is the same in every sector, sector $s$'s share of group income is $\pi_{igs}$, and $Y_{ig} = \xi_{ig} \Phi_{ig} L_{ig}$.


## Depends on

- [Multi-sector Ricardian trade model with Roy labor supply](ricardian-roy-trade-model.md)

## Proof depends on

- [Joint law of a finite independent family of random variables](../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/joint-distribution-of-independent-variables/map-fun-eq-pi-map.md)
- [Change of variables in the Lebesgue integral on the line](../../../Analysis/real-functions/integration/change-of-variables-on-an-interval.md)
- [Euler's gamma integral](../../../Probability/distributions/continuous/gamma-and-chi-square-laws/gamma-distribution/gamma-moments/lintegral-rpow-mul-exp-neg-mul-ioi.md)

## Sources

- S. Galle, A. Rodríguez-Clare and M. Yi, "Slicing the pie: quantifying the aggregate and distributional effects of trade", *Review of Economic Studies* 90(1):331–375, 2023, <https://doi.org/10.1093/restud/rdac020>: Section 2.1, equations (3) and (4) and the remarks after them, which the paper takes from the Roy models of Lagakos and Waugh (*American Economic Review* 2013) and Hsieh, Hurst, Jones and Klenow. (Read in the published version.)
