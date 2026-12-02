# Welfare formulas with multiple sectors

Extend a [quantitative trade model](quantitative-trade-model.md) to sectors $s = 1, \dots, S$.

- **Preferences.** The representative agent of country $j$ has Cobb–Douglas upper-tier shares $\eta_s \ge 0$ with $\sum_s\eta_s = 1$ (the source's sectoral shares $\eta^s_j$ of country $j$; this page takes them common across countries, a labelled narrowing), and Dixit–Stiglitz lower tiers with elasticities $\sigma_s > 1$, so $P_j = \prod_s(P^s_j)^{\eta_s}$.
- **Sectors.** Technology and market structure are as in the model, sector by sector, with sectoral trade costs $\tau^s_{ij}$ and labor $L^s_j$ employed in sector $s$ ($\sum_sL^s_j = L_j$).
- **Shares and restrictions.** $\lambda^s_{ij}$ is the share of $j$'s spending on sector $s$ that goes to $i$. The import demand system of each sector satisfies R3 with trade elasticity $\varepsilon_s < 0$ ("sectoral R3").
- **Path.** Fix a country $j$ and a path of equilibria $s' \mapsto e(s')$, $s' \in [0, 1]$, after foreign shocks in $j$, as in hypothesis (P) of the [welfare formula](ex-post-welfare-formula.md). Along it, $w_j = 1$; $L_j$, the domestic costs $\tau^s_{jj}$, $\xi^s_{jj}$ and the entry costs $f^s_j$ are constant; all variables are differentiable on $(0, 1)$; and $W_j = Y_j/P_j$ and the $\lambda^s_{jj}$ are positive and continuous on $[0, 1]$.

**Theorem.**

1. *(Perfect competition.)* If every sector satisfies the reduced form (D-PC) of the [local price-index identity](local-price-index-identity.md) with costs $c^s_{ij} = w_i\tau^s_{ij}\bar t^{1/(1-\sigma_s)}$, then $\hat W_j = \prod_s(\hat\lambda^s_{jj})^{\eta_s/\varepsilon_s}$.
2. *(Monopolistic competition with free entry.)* Suppose:
    - every sector satisfies (D-MC), with sectoral expenditure $\eta_sY_j$ in place of $Y_j$, together with $n \ge 3$ and $\partial\ln P^s_j/\partial\ln\tau^s_{i'j} \ne 0$;
    - in every sector, free entry gives $\Pi^s_j = w_jN^s_jf^s_j$;
    - sectoral R2 holds, $\Pi^s_j = \zeta_sR^s_j$;
    - sectoral R1 holds, $w_jL^s_j + \Pi^s_j - w_jN^s_jf^s_j = R^s_j$;
    - $L^s_j > 0$ along the path.

    Then $\hat W_j$ ${}= \prod_s(\hat\lambda^s_{jj}/\hat L^s_j)^{\eta_s/\varepsilon_s}$.

**Proof.** Under perfect competition, and under free entry with entry costs paid out of profits, $j$'s income is $Y_j = w_jL_j = L_j$, which is constant. Hence $d\ln W_j = -\sum_s\eta_s\,d\ln P^s_j$.

(1) The proof of part 1 of the [local price-index identity](local-price-index-identity.md) uses only (D-PC), R3 for the import demand system concerned, and constancy of the domestic cost. Applied to sector $s$, it gives $d\ln P^s_j = -\varepsilon_s^{-1}d\ln\lambda^s_{jj}$.

(2) Sectoral R1 and free entry give $w_jL^s_j = R^s_j$. Then R2 gives $N^s_j = \zeta_sL^s_j/f^s_j$, so $d\ln N^s_j = d\ln L^s_j$. Sectoral expenditure $\eta_sY_j$ is constant, so the proofs of parts 2–3 of the local identity apply to sector $s$ and give $d\ln P^s_j = \varepsilon_s^{-1}(-d\ln\lambda^s_{jj} + d\ln L^s_j)$.

In case (1) let $u = \ln W_j - \sum_s(\eta_s/\varepsilon_s)\ln\lambda^s_{jj}$, and in case (2) let

$$u = \ln W_j - \sum_s(\eta_s/\varepsilon_s)(\ln\lambda^s_{jj} - \ln L^s_j).$$

Then $u$ is continuous on $[0, 1]$ with zero derivative on $(0, 1)$. By the mean value theorem, $u(1) = u(0)$; exponentiate.

## Depends on

- [Quantitative trade model (Arkolakis–Costinot–Rodríguez-Clare)](quantitative-trade-model.md)
- [Local price-index identity along a path of equilibria](local-price-index-identity.md)
- [Welfare changes from the domestic expenditure share](ex-post-welfare-formula.md)

## Proof depends on

- [Local price-index identity along a path of equilibria](local-price-index-identity.md)
- [Mean value theorem](../../../Analysis/real-functions/differential-calculus/mean-value-theorem.md)

## Sources

- C. Arkolakis, A. Costinot and A. Rodríguez-Clare, "New trade models, same old gains?", *American Economic Review* 102(1):94–130, 2012, <https://doi.org/10.1257/aer.102.1.94>: Section IV.A, pp. 114–115: the two-tier preferences, the sectoral restrictions and fn. 25 (sectoral R1 written as $w_jL^s_j + \Pi^s_j - w_jN^s_jF^s_j = R^s_j$), and the two formulas. **Derived:** the source refers to its online Appendix for the derivations. This page derives both formulas from the stated sectoral restrictions under the labeled path and reduced-form hypotheses of the [welfare formula](ex-post-welfare-formula.md), sector by sector. Read in the published version.
