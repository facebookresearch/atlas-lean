# Welfare formulas with multiple sectors

Extend a [quantitative trade model](quantitative-trade-model.md) to sectors $s = 1, \dots, S$.

- **Preferences.** The representative agent of country $j$ has Cobb–Douglas upper-tier shares $\eta^s_j \ge 0$ with $\sum_s\eta^s_j = 1$, and Dixit–Stiglitz lower tiers with elasticities $\sigma_s > 1$, so $P_j = \prod_s(P^s_j)^{\eta^s_j}$.
- **Sectors.** Technology and market structure are as in the model, sector by sector, with sectoral trade costs $\tau^s_{ij}$ and labor $L^s_j$ employed in sector $s$ ($\sum_sL^s_j = L_j$).
- **Shares and restrictions.** $\lambda^s_{ij}$ is the share of $j$'s spending on sector $s$ that goes to $i$. The import demand system of each sector satisfies R3 with trade elasticity $\varepsilon_s < 0$ ("sectoral R3").

**Theorem.** For any foreign shock in country $j$:

1. *(Perfect competition.)* Under sectoral R3, $\hat W_j = \prod_s(\hat\lambda^s_{jj})^{\eta^s_j/\varepsilon_s}$.
2. *(Monopolistic competition with free entry.)* Under sectoral R1, R2 and R3 with free entry, $\hat W_j = \prod_s(\hat\lambda^s_{jj}/\hat L^s_j)^{\eta^s_j/\varepsilon_s}$.

## Depends on

- [Quantitative trade model (Arkolakis–Costinot–Rodríguez-Clare)](quantitative-trade-model.md)
- [Welfare changes from the domestic expenditure share](ex-post-welfare-formula.md)

## Proof depends on

No page.

## Sources

- C. Arkolakis, A. Costinot and A. Rodríguez-Clare, "New trade models, same old gains?", *American Economic Review* 102(1):94–130, 2012, <https://doi.org/10.1257/aer.102.1.94>: Section IV.A, pp. 114–115: the two-tier preferences, the sectoral restrictions and fn. 25 (sectoral R1 written as $w_jL^s_j + \Pi^s_j - w_jN^s_jF^s_j = R^s_j$), and the two formulas. Read in the published version.
