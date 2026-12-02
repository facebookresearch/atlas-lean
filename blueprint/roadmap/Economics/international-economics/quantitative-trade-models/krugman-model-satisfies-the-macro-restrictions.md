# The Krugman model satisfies the macro-level restrictions

The *Krugman economy* is the special case of a [quantitative trade model](quantitative-trade-model.md) with:

- monopolistic competition with free entry;
- one technique ($\underline t = \bar t = 1$);
- no fixed exporting costs;
- a degenerate distribution of unit labor requirements: every firm of country $i$ has $\alpha_{ij} = \alpha_i > 0$ for every destination $j$.

All $\tau_{ij}$ are finite, and the equilibrium relations are as follows.

- **Prices and demand.** A firm of $i$ charges $p_{ij} = \kappa w_i\tau_{ij}\alpha_i$ in $j$, with $\kappa = \sigma/(\sigma - 1)$. Every country is served by every other, so

    $$P_j^{1-\sigma} = \sum_iN_i(\kappa w_i\tau_{ij}\alpha_i)^{1-\sigma}, \qquad X_{ij} = N_i\Bigl(\frac{\kappa w_i\tau_{ij}\alpha_i}{P_j}\Bigr)^{1-\sigma}Y_j.$$

- **Free entry.** Each entrant hires $f_i > 0$ units of labor, and variable profits $\Pi_i = R_i/\sigma$ equal entry costs: $\Pi_i = w_iN_if_i$.
- **Labor-market clearing.** $w_iL_i = w_iN_if_i + \frac{\sigma - 1}{\sigma}R_i$.
- **Budget.** $Y_i = w_iL_i + \Pi_i - w_iN_if_i$.

**Theorem.** In every equilibrium of the Krugman economy:

1. *(R1)* $R_i = Y_i = w_iL_i$ for every $i$.
2. *(R2)* $\Pi_i = R_i/\sigma$ for every $i$.
3. *(R3′, hence R3)* $X_{ij} = \chi_{ij}N_i(w_i\tau_{ij})^{\varepsilon}$ $Y_j\big/\sum_{i'}\chi_{i'j}N_{i'}(w_{i'}\tau_{i'j})^{\varepsilon}$, with $\varepsilon = 1 - \sigma$ and $\chi_{ij} = \alpha_i^{1-\sigma}$.
4. $N_j = L_j/(\sigma f_j)$, and $W_j = Y_j/P_j = \kappa^{-1}\alpha_j^{-1}\tau_{jj}^{-1}$ $L_j\,N_j^{1/(\sigma-1)}\lambda_{jj}^{1/(1-\sigma)}$.

    Hence, between any two equilibria with the same $L_j$, $f_j$, $\alpha_j$ and $\tau_{jj}$, $\hat W_j = \hat\lambda_{jj}^{1/\varepsilon}$.

**Proof.**

- (2) Each firm's variable profit is $1/\sigma$ of its revenue, by the markup $\kappa$. Summing over firms gives $\Pi_i = R_i/\sigma$.
- (1) Free entry makes the budget read $Y_i = w_iL_i$. Labor-market clearing and free entry give $w_iL_i = R_i/\sigma + (\sigma - 1)R_i/\sigma = R_i$.
- (3) Substitute $P_j$ into $X_{ij}$; the common factor $\kappa^{1-\sigma}$ cancels.
- (4) By (1), (2) and free entry, $w_jN_jf_j = w_jL_j/\sigma$. Taking $i = j$ in the demand formula gives $\lambda_{jj}$ ${}= N_j(\kappa w_j\tau_{jj}\alpha_j)^{1-\sigma}/P_j^{1-\sigma}$, so $P_j = \kappa w_j\tau_{jj}\alpha_jN_j^{1/(1-\sigma)}$ $\lambda_{jj}^{-1/(1-\sigma)}$. Then use $Y_j = w_jL_j$. For the last claim, $N_j$ and the remaining factors are equal in the two equilibria, and $W'_j/W_j = (\lambda'_{jj}/\lambda_{jj})^{1/(1-\sigma)}$.

## Depends on

- [Quantitative trade model (Arkolakis–Costinot–Rodríguez-Clare)](quantitative-trade-model.md)

## Proof depends on

No page: the proof uses the accounting identities above.

## Sources

- C. Arkolakis, A. Costinot and A. Rodríguez-Clare, "New trade models, same old gains?", *American Economic Review* 102(1):94–130, 2012, <https://doi.org/10.1257/aer.102.1.94>: Section II.C, fn. 15, p. 106 ("In Krugman (1980), we simply have a degenerate distribution of unit labor requirements and fixed trade costs; R1 trivially holds in the absence of fixed exporting costs; and R2, R3, and R3′ are direct implications of Dixit-Stiglitz preferences. Accordingly, Krugman (1980) leads to the same welfare predictions as a simple Armington model"). **Derived:**
  - The equilibrium relations are written out here and taken as the definition, as on the model page.
  - The R1 computation, the profit share $1/\sigma$ and part 4 are written out here.
  - Part 4 is an exact identity between any two equilibria with the same $L_j$, $f_j$, $\alpha_j$ and $\tau_{jj}$, as for the Armington model.

  Read in the published version.
