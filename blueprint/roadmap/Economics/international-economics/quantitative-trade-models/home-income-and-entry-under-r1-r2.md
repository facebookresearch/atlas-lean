# Home income and entry under balanced trade and constant profit shares

Let a [quantitative trade model](quantitative-trade-model.md) satisfy R1 and R2, write $\zeta_j$ for the constant profit share of R2 ($\Pi_j = \zeta_jR_j$), and fix a country $j$. As in the source, labor is fully employed and the representative agent's expenditure equals its income. *(These are the budget identities used here.)* The income is:

- under perfect competition, $w_jL_j$ (profits are zero);
- under monopolistic competition with restricted entry, $w_jL_j + \Pi_j$;
- under free entry, $w_jL_j + \Pi_j - w_jN_jf_j$, where entry costs are paid out of profits and free entry gives $\Pi_j = w_jN_jf_j$.

**Theorem.**

1. In every equilibrium, $Y_j = w_jL_j$ under perfect competition and under free entry, and $Y_j = w_jL_j/(1 - \zeta_j)$ under restricted entry (where $\zeta_j < 1$ whenever $j$'s firms sell a positive amount). Under free entry, moreover, $N_j = \zeta_jL_j/f_j$.
2. Consider two equilibria with the same $L_j$, $f_j$ and market structure. Then $\hat Y_j = \hat w_j$, and the measure of goods that can be produced in $j$ is unchanged: $\hat N_j = 1$. (Under restricted entry $N_j = \bar N_j$; under perfect competition all blueprints are available.)
3. Hence, if country $j$'s labor is the numeraire in both equilibria ($w_j = w'_j = 1$), then $\hat Y_j = 1$ and $\hat W_j = 1/\hat P_j$.

**Proof.**

- (1) By R1, $R_j = Y_j$, and by R2, $\Pi_j = \zeta_jY_j$.
  - Perfect competition: $\Pi_j = 0$ and $Y_j = w_jL_j$.
  - Restricted entry: $Y_j = w_jL_j + \zeta_jY_j$, so $(1 - \zeta_j)Y_j = w_jL_j$. Moreover $\zeta_j < 1$, because $R_j - \Pi_j$ covers the variable costs, which are positive when sales are positive.
  - Free entry: $Y_j = w_jL_j + \Pi_j - w_jN_jf_j = w_jL_j$, and $w_jN_jf_j = \Pi_j = \zeta_jw_jL_j$ gives $N_j = \zeta_jL_j/f_j$.
- (2) Divide the expressions of part 1 for the two equilibria; $\zeta_j$ is the same in both because R2 holds at every equilibrium.
- (3) $W_j = Y_j/P_j$ and $\hat Y_j = \hat w_j = 1$.

## Depends on

- [Quantitative trade model (Arkolakis–Costinot–Rodríguez-Clare)](quantitative-trade-model.md)

## Proof depends on

No page: the proof combines the budget identities with R1 and R2, as shown above.

## Sources

- C. Arkolakis, A. Costinot and A. Rodríguez-Clare, "New trade models, same old gains?", *American Economic Review* 102(1):94–130, 2012, <https://doi.org/10.1257/aer.102.1.94>: Appendix A, Proof of Proposition 1, Step 1 for perfect competition (p. 120) and Steps 1 and 5 for monopolistic competition (pp. 125, 127) ("labor market clearing and the representative agent's budget constraint imply $Y_j = L_j$ since $\Pi_j = N_jF_j$"; "By R1 and R2, we must also have $\Pi_j = \zeta Y_j$ with $0 < \zeta < 1$"); the use of $\hat N_i = 1$ and $\hat Y_i = \hat w_i$ in the proof of Proposition 2, p. 128; fn. 21, p. 111. **Derived:** the source states these steps in differential form ($dY_j = 0$, $d\ln N_j = 0$); the page states them for any two equilibria. The budget identities are the source's, stated here as hypotheses. The source writes $F_j$ for the entry cost, written $f_j$ on the model page. Read in the published version.
