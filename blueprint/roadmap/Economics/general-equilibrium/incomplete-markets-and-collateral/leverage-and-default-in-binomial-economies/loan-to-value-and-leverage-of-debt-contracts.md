# Loan to value and leverage of debt contracts

In a [two-period collateral economy with debt contracts](two-period-collateral-economy-with-debt-contracts.md), let $(p, \pi)$ be prices with $p > 0$.

- For a contract $j \in J$ with $\pi_j > 0$, the *gross interest rate* of $j$ is $1 + r_j = j / \pi_j$.
- The *loan to value* of $j$ is $\mathrm{LTV}_j = \pi_j / p$, its *margin* is $m_j = 1 - \mathrm{LTV}_j$, and, when $m_j > 0$, its *leverage* is $1 / m_j$.

Let $\varphi^h \in \mathbb{R}^J$ be the contract trades of investors $h \in H$, with $\varphi^h_j > 0$ the number of contracts $j$ that $h$ sells, and $y^h \ge 0$ their asset holdings. Write $\sigma^h = \sum_{j \in J} \max\{0, \varphi^h_j\}$ for the number of contracts $h$ sells and $\sigma = \sum_{h \in H} \sigma^h$.

- When $\sigma > 0$, the *average loan to value* of the asset is

    $$\mathrm{LTV}_Y = \frac{\sum_{h \in H} \sum_{j \in J} \max\{0, \varphi^h_j\}\, \pi_j}{\sigma\, p},$$

    the trade-weighted average of $\mathrm{LTV}_j$ over the contracts sold.

- When $\sum_{h \in H} y^h_{0*} > 0$, the *diluted average loan to value* is

    $$\mathrm{DLTV}_Y = \frac{\sum_{h \in H} \sum_{j \in J} \max\{0, \varphi^h_j\}\, \pi_j}{\sum_{h \in H} y^h_{0*}\, p}.$$

- For an investor $h$ with $\sigma^h > 0$, the *investor loan to value* is

    $$\mathrm{LTV}_h = \frac{\sum_{j \in J} \max\{0, \varphi^h_j\}\, \pi_j}{\sigma^h\, p},$$

    and, when $y^h > 0$, the *diluted investor loan to value* is

    $$\mathrm{DLTV}_h = \frac{\sum_{j \in J} \max\{0, \varphi^h_j\}\, \pi_j}{y^h\, p}.$$

When the trades and holdings belong to a collateral equilibrium, the collateral constraint $\sigma^h \le y^h$ gives $\mathrm{LTV}_h \ge \mathrm{DLTV}_h$. Market clearing gives $\sum_h y^h = \sum_h y^h_{0*}$, so $\sigma \le \sum_h y^h_{0*}$ and $\mathrm{LTV}_Y \ge \mathrm{DLTV}_Y$. Both inequalities use $\pi \ge 0$, which holds for equilibrium prices.

The source divides $\mathrm{DLTV}_Y$ by the total endowment of the asset and $\mathrm{DLTV}_h$ by investor $h$'s own holding $y^h$. This page keeps both denominators as printed.

## Depends on

- [Two-period collateral economy with debt contracts](two-period-collateral-economy-with-debt-contracts.md)

## Proof depends on

None.

## Sources

- A. Fostel and J. Geanakoplos, "Leverage and default in binomial economies: a complete characterization", *Econometrica* 83(6):2191–2229, 2015, <https://doi.org/10.3982/ECTA11618>: Section 3.1.3, equation (2) (the gross interest rate), and Section 3.1.4, equations (3)–(5) (loan to value, margin, leverage, and the average, diluted and investor loans to value), pp. 2199–2200.
