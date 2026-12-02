# Ex ante changes in trade shares under the strong CES restriction

Let a [quantitative trade model](quantitative-trade-model.md) satisfy R1, R2 and R3′ with trade elasticity $\varepsilon < 0$. Consider two equilibria that differ only in the variable trade costs, $\tau \to \tau'$, with labor endowments, entry costs, fixed-cost parameters and market structure unchanged. Assume all $\tau_{ij}, \tau'_{ij}$ are finite. Write $\hat\tau_{ij} = \tau'_{ij}/\tau_{ij}$, and take country $j$'s labor as numeraire in both equilibria, so that $\hat w_j = 1$. Let $\lambda_{ij}$ and $Y_i$ be the initial expenditure shares and expenditures.

**Theorem.**

1. For all $i, j'$:

    $$\displaystyle\lambda'_{ij'} = \frac{\lambda_{ij'}(\hat w_i\hat\tau_{ij'})^{\varepsilon}}{\sum_{i'=1}^n\lambda_{i'j'}(\hat w_{i'}\hat\tau_{i'j'})^{\varepsilon}}.$$

2. If $\tau'_{jj} = \tau_{jj}$, then

    $$\displaystyle\hat\lambda_{jj} = \frac{1}{\sum_{i=1}^n\lambda_{ij}(\hat w_i\hat\tau_{ij})^{\varepsilon}}.$$

    (11)

3. For every country $i$,

    $$\hat w_iY_i = \sum_{j'=1}^n\frac{\lambda_{ij'}(\hat w_i\hat\tau_{ij'})^{\varepsilon}}{\sum_{i'=1}^n\lambda_{i'j'}(\hat w_{i'}\hat\tau_{i'j'})^{\varepsilon}}\,\hat w_{j'}Y_{j'}. \tag{12}$$

**Proof.** By [home income and entry under balanced trade and constant profit shares](home-income-and-entry-under-r1-r2.md), applied to every country, $\hat N_i = 1$ and $\hat Y_i = \hat w_i$ for all $i$. The coefficients $\chi_{ij'}$ of R3′ depend only on structural parameters other than $\tau$, so they are the same in both equilibria.

(1) R3′ in the new equilibrium gives

$$\lambda'_{ij'} = \chi_{ij'}N_i(w'_i\tau'_{ij'})^\varepsilon/\sum_{i'}\chi_{i'j'}N_{i'}(w'_{i'}\tau'_{i'j'})^\varepsilon.$$

Write $w'_i\tau'_{ij'} = (w_i\tau_{ij'})\hat w_i\hat\tau_{ij'}$, and divide numerator and denominator by $D_{j'} = \sum_{i'}\chi_{i'j'}N_{i'}(w_{i'}\tau_{i'j'})^\varepsilon$. R3′ in the initial equilibrium says $\chi_{ij'}N_i(w_i\tau_{ij'})^\varepsilon/D_{j'} = \lambda_{ij'}$.

(2) Take $i = j' = j$ in (1) and use $\hat w_j\hat\tau_{jj} = 1$.

(3) By R1 in the new equilibrium, $Y'_i = \sum_{j'}X'_{ij'} = \sum_{j'}\lambda'_{ij'}Y'_{j'}$. Substitute (1), $Y'_i = \hat w_iY_i$ and $Y'_{j'} = \hat w_{j'}Y_{j'}$.

## Depends on

- [Quantitative trade model (Arkolakis–Costinot–Rodríguez-Clare)](quantitative-trade-model.md)

## Proof depends on

- [Home income and entry under balanced trade and constant profit shares](home-income-and-entry-under-r1-r2.md)

## Sources

- C. Arkolakis, A. Costinot and A. Rodríguez-Clare, "New trade models, same old gains?", *American Economic Review* 102(1):94–130, 2012, <https://doi.org/10.1257/aer.102.1.94>: Proposition 2, (11)–(12), p. 105, and its proof in the Appendix, pp. 127–128, (B1)–(B5). This page states the hypothesis $\tau'_{jj} = \tau_{jj}$ (country $j$'s domestic trade cost is unchanged) explicitly in part 2. Part 3 is stated for every $i$; for $i \ne j$ it is (12). Read in the published version.
