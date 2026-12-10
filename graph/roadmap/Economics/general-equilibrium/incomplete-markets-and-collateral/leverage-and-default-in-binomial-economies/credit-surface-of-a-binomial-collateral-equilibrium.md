# Credit surface of a binomial collateral equilibrium

Consider a binomial [two-period collateral economy with debt contracts](two-period-collateral-economy-with-debt-contracts.md) satisfying the hypotheses of [binomial state pricing](binomial-state-pricing.md): $0 < d_D < d_U$, $j^* = d_D \in J$, positive weights $\beta_h \gamma^h_s$ and a positive total asset endowment. Let $(p, \pi')$ be the prices of the no-default equilibrium given there, priced by state prices $a > 0$ and $b > 0$:

$$p = a d_U + b d_D > 0, \qquad \pi'_j = a \min\{j, d_U\} + b \min\{j, d_D\} \quad (j \in J).$$

The *credit surface* is the set of pairs $\bigl(\mathrm{LTV}_j, 1 + r_j\bigr)$ for $j \in J$ with $0 < j \le d_U$, made of the [loan to value](loan-to-value-and-leverage-of-debt-contracts.md) and the gross interest rate of each contract at these prices. Contracts $j > d_U$ deliver what $d_U$ delivers.

**Theorem.** On $J \cap (0, d_U]$:

1. $\mathrm{LTV}_j = \pi'_j / p$ is strictly increasing in $j$. So the credit surface is the graph of a function of the loan to value.
2. $1 + r_j = 1/(a + b)$ for $j \le d_D$. This is the riskless gross rate, the same for all contracts that never default.
3. $1 + r_j$ is strictly increasing in $j$, and hence in $\mathrm{LTV}_j$, for $d_D \le j \le d_U$.
4. If $d_U \in J$, then $\mathrm{LTV}_{d_U} = 1$.

So borrowers pay the riskless rate up to the loan to value $\mathrm{LTV}_{j^*} = (a + b) d_D / p$ of the max min contract. A larger loan on the same collateral costs a strictly higher rate, up to a loan to value of $100\%$.

**Proof.**

- For $0 < j \le d_D$, $\pi'_j = (a + b) j$.
- For $d_D \le j \le d_U$, $\pi'_j = a j + b d_D$.

Both expressions are strictly increasing in $j$ because $a > 0$ and $a + b > 0$, and they agree at $j = d_D$. This proves part 1, since $p > 0$.

For $j \le d_D$, $1 + r_j = j / \pi'_j = 1/(a + b)$. For $d_D \le j \le d_U$, $1 + r_j = j / (a j + b d_D)$, whose derivative in $j$ is $b d_D / (a j + b d_D)^2 > 0$. This proves parts 2 and 3.

Finally $\pi'_{d_U} = a d_U + b d_D = p$. ∎

This page proves that contract prices are strictly increasing in the promise and that interest rates strictly increase with the loan to value, for the prices provided by the binomial state pricing corollary. Contracts that nobody trades have no market price, which is why the statement is about these prices.

## Depends on

- [Two-period collateral economy with debt contracts](two-period-collateral-economy-with-debt-contracts.md)
- [Loan to value and leverage of debt contracts](loan-to-value-and-leverage-of-debt-contracts.md)
- [Binomial state pricing](binomial-state-pricing.md)

## Proof depends on

None.

## Sources

- A. Fostel and J. Geanakoplos, "Leverage and default in binomial economies: a complete characterization", *Econometrica* 83(6):2191–2229, 2015, <https://doi.org/10.3982/ECTA11618>: Section 3.1.8, the Credit Surface, pp. 2202–2203, with footnotes 8, 11 and 12, which refer the monotonicity in the binomial case to the Binomial State Pricing Corollary.
