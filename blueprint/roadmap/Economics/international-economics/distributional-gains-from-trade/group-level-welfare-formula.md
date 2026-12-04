# Group-level welfare effects of trade shocks

In the [multi-sector Ricardian trade model with Roy labor supply](ricardian-roy-trade-model.md), consider a *foreign shock* for country $i$: a change of trade costs $\tau_{jls}$ for $j \ne l$ or of foreign technology levels $T_{js}$, $j \ne i$, with $\hat T_{is} = 1$ and $\hat A_{igs} = 1$ for all $g$ and $s$, where $\hat x = x'/x$ compares the new equilibrium with the initial one. Let $\lambda_{iis}$ be country $i$'s domestic expenditure share in sector $s$ and $\pi_{igs}$ the share of group $ig$ working in sector $s$.

**Theorem.** The change in the real income of group $g$ of country $i$ is

$$\hat W_{ig} = \prod_{s} \hat\lambda_{iis}^{-\beta_{is}/\theta_s} \cdot \prod_{s} \hat\pi_{igs}^{-\beta_{is}/\kappa_{ig}}.$$

The first factor is the multi-sector gains-from-trade formula of Arkolakis, Costinot and Rodríguez-Clare, common to all groups; the second captures the distributional effect, through the reallocation of the group across sectors, scaled by the dispersion $1/\kappa_{ig}$ of workers' sectoral abilities.

**Proof.** Cobb–Douglas preferences give $\hat W_{ig} = \hat Y_{ig} \prod_s \hat P_{is}^{-\beta_{is}}$. From the price index and the trade shares with $\hat T_{is} = 1$, $\hat P_{is} = \hat w_{is} \hat\lambda_{iis}^{1/\theta_s}$; from [sectoral labor supply](roy-labor-supply-with-frechet-abilities.md) with $\hat A_{igs} = 1$, $\hat Y_{ig} = \hat w_{is} \hat\pi_{igs}^{-1/\kappa_{ig}}$ for every $s$. Substitute, using $\sum_s \beta_{is} = 1$.

## Depends on

- [Multi-sector Ricardian trade model with Roy labor supply](ricardian-roy-trade-model.md)

## Proof depends on

- [Sectoral labor supply with Fréchet abilities](roy-labor-supply-with-frechet-abilities.md)

## Sources

- S. Galle, A. Rodríguez-Clare and M. Yi, "Slicing the pie: quantifying the aggregate and distributional effects of trade", *Review of Economic Studies* 90(1):331–375, 2023, <https://doi.org/10.1093/restud/rdac020>: Section 2.3, equation (11), the derivation before Proposition 1 and Proposition 1, equation (12). (Read in the published version.)
