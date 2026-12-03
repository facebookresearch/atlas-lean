# Special valuation functions

Valuation functions $\mathbb{V} : \mathbb{R} \to [0, 1]$, with $\mathbb{V}(y) = 1$ for $y \ge 1 + k$ and $\mathbb{V}(y) = r(y)$ for $y < 1 + k$, where $k \ge 0$ and $r : (-\infty, 1 + k) \to [0, 1]$ is non-decreasing and right-continuous, are as in [portfolio compression in a payment network](portfolio-compression-in-a-payment-network.md); a node $j$ with equity $E_j$ and total obligations $\bar L_j > 0$ pays the fraction $\mathbb{V}((E_j + \bar L_j)/\bar L_j)$ of its obligations. Write $y^+ = \max(y, 0)$. The following are valuation functions.

1. *Eisenberg–Noe*: $k = 0$ and $\mathbb{V}^{\text{EN}}(y) = \min\{1, y^+\}$.
2. *Rogers–Veraart* with equal bankruptcy cost parameters $\alpha = \beta \in [0, 1]$: $k = 0$, $\mathbb{V}^{\text{RV}}(y) = 1$ for $y \ge 1$ and $\mathbb{V}^{\text{RV}}(y) = \beta y^+$ for $y < 1$.
3. *Zero recovery*: for $k \ge 0$, $\mathbb{V}^{\text{zero}}(y) = \mathbf{1}_{\{y \ge 1 + k\}}$; with initial margins, for $\tilde J \in [0, 1]$, $\mathbb{V}^{\text{zero}; \tilde J}(y)$ $= \mathbf{1}_{\{y \ge 1 + k\}}$ $+ \tilde J \, \mathbf{1}_{\{y < 1 + k\}}$, so $\mathbb{V}^{\text{zero}; 0} = \mathbb{V}^{\text{zero}}$.
4. *Initial margins*: for $\tilde J \ge 0$ and $\beta \in [0, 1]$, $k = 0$, $\mathbb{V}^{\text{InitialMargin}}(y) = 1$ for $y \ge 1$ and $\mathbb{V}^{\text{InitialMargin}}(y)$ $= \min\{1, \tilde J + \beta y^+\}$ for $y < 1$. With $\beta = 0$ and $\tilde J \le 1$ it equals $\mathbb{V}^{\text{zero}; \tilde J}$ for $k = 0$.

In each case $r$ is non-decreasing, right-continuous (it is continuous in cases 1, 2 and 4 and constant in case 3) and takes values in $[0, 1]$: in case 1, $\min\{1, y^+\} \in [0, 1]$; in case 2, $0 \le \beta y^+ < 1$ for $y < 1$; in case 4, $\min\{1, \cdot\} \le 1$.

## Depends on

- [Portfolio compression in a payment network](portfolio-compression-in-a-payment-network.md): valuation functions.

## Proof depends on

- The page states definitions and checks the conditions directly.

## Sources

- L. A. M. Veraart, “When does portfolio compression reduce systemic risk?”, *Mathematical Finance* 32(3) (2022), 727–778, <https://doi.org/10.1111/mafi.12346>; published open-access version in the LSE repository: <https://researchonline.lse.ac.uk/id/eprint/113638/3/Mathematical_Finance_2022_Veraart_When_does_portfolio_compression_reduce_systemic_risk.pdf>: Section 3.2, Remark 3.7 ((16)–(19)) and Definition 3.8 ((20)).
