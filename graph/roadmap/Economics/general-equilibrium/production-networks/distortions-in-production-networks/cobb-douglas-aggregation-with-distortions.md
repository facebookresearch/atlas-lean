# Cobb–Douglas aggregation with distortions

In the Cobb–Douglas economy of [Cobb–Douglas prices with distortions](cobb-douglas-prices-with-distortions.md), let $\beta^{\top} = v^{\top}\mathcal L$ be the influence vector.

**Theorem.**

1. Globally, productivity shocks do not move the labor wedge, and $\partial\log A/\partial\log a_i = \beta_i$ for every sector $i$.
2. At the efficient steady state, $\partial\log A/\partial\log\varphi_i = 0$ and $\partial\log\Lambda/\partial\log\varphi_i = \beta_i$.

Consequently, the Domar weights at the efficient steady state are $\lambda_i = \beta_i$.

## Depends on

- [Cobb–Douglas prices with distortions](cobb-douglas-prices-with-distortions.md)
- [Efficiency and labor wedges](efficiency-and-labor-wedges.md)

## Proof depends on

- [Cobb–Douglas prices with distortions](cobb-douglas-prices-with-distortions.md)
- [Efficiency and labor wedges](efficiency-and-labor-wedges.md)

## Proof sketch

A proof must:

- compute the real wage $W/P_C$ from [Cobb–Douglas prices with distortions](cobb-douglas-prices-with-distortions.md), with $\log P_C = v^{\top}\log p$ up to a constant, so that $\log(W/P_C) = \beta^{\top}(\log a + \log\varphi) + \text{const}$;
- obtain $C$ and $L$ in closed form, using the labor condition and the fact that, under Cobb–Douglas, each sector's labor share of its revenue is fixed by $\alpha_i$ and $\varphi_i$;
- read off $A = C/L$ and $\Lambda$ from the definitions in [efficiency and labor wedges](efficiency-and-labor-wedges.md). This shows that $a$ enters $A$ through $\beta^{\top}\log a$ globally and does not enter $\Lambda$, and gives the derivatives in $\varphi$ at $\varphi = \mathbf 1$.

The last claim then follows by comparing with that page's Theorem.

## Sources

- S. Bigio and J. La'O, "Distortions in production networks", *The Quarterly Journal of Economics* 135(4):2187–2253, 2020, <https://doi.org/10.1093/qje/qjaa018>: Section 4.2, Theorem 3, equations (17)–(19). Locators are to the working paper of April 22, 2020, whose text was read, with page numbers as printed; the published numbering was not checked. Pages 17–19.
