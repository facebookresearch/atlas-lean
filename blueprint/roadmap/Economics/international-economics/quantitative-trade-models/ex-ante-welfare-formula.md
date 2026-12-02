# Ex ante welfare effects of changes in variable trade costs

Let a [quantitative trade model](quantitative-trade-model.md) satisfy restrictions R1, R2 and the strong CES restriction R3′ with trade elasticity $\varepsilon < 0$. Consider a change of variable trade costs from $\tau$ to $\tau'$, all finite, with $\hat\tau_{ij} = \tau'_{ij}/\tau_{ij}$, in which country $j$'s domestic cost is unchanged, $\tau'_{jj} = \tau_{jj}$, and all other parameters are fixed. Let $\lambda_{ij}$ and $y_i$ be the initial expenditure shares and total expenditures.

**Theorem.** With country $j$'s wage as numeraire, $\hat w_j = 1$, the wage changes $\{\hat w_i\}_{i \ne j}$ solve

$$\hat w_i = \sum_{j'=1}^{n}\frac{\lambda_{ij'}\hat w_{j'}y_{j'}(\hat w_i\hat\tau_{ij'})^{\varepsilon}}{y_i\sum_{i'=1}^{n}\lambda_{i'j'}(\hat w_{i'}\hat\tau_{i'j'})^{\varepsilon}},$$

the change in country $j$'s domestic expenditure share is

$$\hat\lambda_{jj} = \frac{1}{\sum_{i=1}^{n}\lambda_{ij}(\hat w_i\hat\tau_{ij})^{\varepsilon}},$$

and, if the path hypothesis (P) of the [welfare formula](ex-post-welfare-formula.md) holds for this change, the change in real income is $\hat W_j = \hat\lambda_{jj}^{1/\varepsilon}$.

**Proof.** The first two displays are parts 3 and 2 of [ex ante changes in trade shares under the strong CES restriction](ex-ante-trade-shares.md) (with $y_i = Y_i$). Since only variable trade costs change and $\tau'_{jj} = \tau_{jj}$, the change is a foreign shock in country $j$. R3′ implies R3 with the same $\varepsilon$, so under (P) the [welfare formula](ex-post-welfare-formula.md) gives $\hat W_j = \hat\lambda_{jj}^{1/\varepsilon}$.

## Depends on

- [Quantitative trade model (Arkolakis–Costinot–Rodríguez-Clare)](quantitative-trade-model.md)
- [Welfare changes from the domestic expenditure share](ex-post-welfare-formula.md)

## Proof depends on

- [Ex ante changes in trade shares under the strong CES restriction](ex-ante-trade-shares.md)
- [Welfare changes from the domestic expenditure share](ex-post-welfare-formula.md)

## Sources

- C. Arkolakis, A. Costinot and A. Rodríguez-Clare, "New trade models, same old gains?", *American Economic Review* 102(1):94–130, 2012, <https://doi.org/10.1257/aer.102.1.94>: Section II.C, Proposition 2 and equations (11)–(12), with (9), p. 105, and its proof in the Appendix, pp. 127–128. This page states the hypothesis $\tau'_{jj} = \tau_{jj}$ (country $j$'s domestic trade cost is unchanged) explicitly. (Read in the published version.)
