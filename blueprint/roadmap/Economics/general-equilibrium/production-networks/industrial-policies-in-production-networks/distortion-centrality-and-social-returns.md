# Distortion centrality and social returns

In a [distorted equilibrium](distorted-equilibrium.md) with every $Q_i > 0$, add a government with public consumption $G$, financed by a lump-sum tax $T$ (so $C = WL - T$), that pays a subsidy $\tau_{ij}$ on sector $i$'s purchases of good $j$, so that the producer pays $(1 - \tau_{ij} + \chi_{ij})P_j$ per unit and the government spends $\tau_{ij}P_jM_{ij}$ (for labor: $(1 - \tau_{iL})W$ and $\tau_{iL}WL_i$), and adjusts $G$ to balance its budget with $T$ fixed. Suppose the equilibrium is differentiable in the subsidy at $0$.

**Theorem.** The social value of policy expenditure $SV_{ij} = -\dfrac{dC/d\tau_{ij}}{dG/d\tau_{ij}}\Bigm|_{\tau = 0}$ equals $\xi_i$, for every input $j$ of sector $i$, labor included.

## Depends on

- [Distorted equilibrium](distorted-equilibrium.md)

## Proof depends on

- [Influence and sectoral shocks in a distorted equilibrium](influence-and-sectoral-shocks-in-a-distorted-equilibrium.md)
- [Production elasticities in a distorted equilibrium](production-elasticities-in-a-distorted-equilibrium.md)

## Proof sketch

A proof must:

- note that the subsidy enters sector $i$'s unit cost exactly like a fall in $\ln(1 + \chi_{ik})$. So by [influence and sectoral shocks in a distorted equilibrium](influence-and-sectoral-shocks-in-a-distorted-equilibrium.md), $d\ln C/d\tau_{ik} = \mu_i\sigma_{ik}$ at $\tau_{ik} = 0$;
- compute the marginal cost $P_kM_{ik}$ at $\tau_{ik} = 0$, and write

    $$C\mu_i\sigma_{ik}/(P_kM_{ik}) = \mu_i\sigma_{ik}/(\gamma_i\omega_{ik}) = \xi_i\,PR_{ik},$$

    using $C = WL$ and [production elasticities in a distorted equilibrium](production-elasticities-in-a-distorted-equilibrium.md);

- for public expenditure, show that the lump-sum tax leaves the price system unchanged, so the same derivative applies;
- for a set of inputs, sum over $k \in \Theta_i$.

## Sources

- E. Liu, "Industrial policies in production networks", *The Quarterly Journal of Economics* 134(4):1883–1948, 2019, <https://doi.org/10.1093/qje/qjz024>: Section III.A, Proposition 1, p. 1899.
