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

- show that, at $\tau = 0$, the subsidy raises factor income like an input-augmenting productivity shock to sector $i$: by [influence and sectoral shocks in a distorted equilibrium](influence-and-sectoral-shocks-in-a-distorted-equilibrium.md), $dC/d\tau_{ij} = d(WL)/d\tau_{ij} = WL\,\mu_i\,\omega_{ij}$ (for labor, $\omega^L_i$ in place of $\omega_{ij}$);
- show that, since every subsidy is $0$ at $\tau = 0$, subsidy spending changes only through the targeted input, so that $dG/d\tau_{ij} = -P_jM_{ij} = -WL\,\gamma_i\,\omega_{ij}$;
- divide the two: $SV_{ij} = \mu_i/\gamma_i = \xi_i$.

## Sources

- E. Liu, "Industrial policies in production networks", *The Quarterly Journal of Economics* 134(4):1883–1948, 2019, <https://doi.org/10.1093/qje/qjz024>: Section III.A, Proposition 1, p. 1899.
