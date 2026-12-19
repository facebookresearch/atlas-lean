# Binomial no-default theorem

In a binomial [two-period collateral economy with debt contracts](two-period-collateral-economy-with-debt-contracts.md), with the states labelled so that $0 < d_D < d_U$, as the source assumes, so that the max min contract is $j^* = \min\{d_U, d_D\} = d_D$, suppose that $j^*$ belongs to $J$, and let $\bigl((p, \pi), (c^h, y^h, \varphi^h)_{h \in H}\bigr)$ be a collateral equilibrium.

**Theorem.** There are $\bar y^h \ge 0$ and $\bar\varphi^h \in \mathbb{R}^J$ with $\bar\varphi^h_j = 0$ for every $j \ne j^*$ such that $\bigl((p, \pi), (c^h, \bar y^h, \bar\varphi^h)_{h \in H}\bigr)$ is a collateral equilibrium. In it only the contract $j^*$, which never defaults, is traded, and prices and consumptions are those of the given equilibrium.

**Proof.** Let

$$w^h = y^h (d_U, d_D) - \sum_j \varphi^h_j \bigl(\min\{j, d_U\}, \min\{j, d_D\}\bigr)$$

be the net payoff of investor $h$'s portfolio.

1. *Payoff cone and state prices.* By [state prices of a binomial collateral equilibrium](payoff-cone-of-collateralized-portfolios.md), parts 1–4, $w^h_U \ge w^h_D \ge 0$, and there are unique $a, b$ with $p = a d_U + b d_D$ and $\pi_{j^*} = (a + b) j^*$ such that every equilibrium portfolio costs $a w^h_U + b w^h_D$.
2. *Construction.* Put $\bar y^h = (w^h_U - w^h_D)/(d_U - d_D) \ge 0$ and $\bar\varphi^h_{j^*} = \bar y^h - w^h_D / j^* \le \bar y^h$, with $\bar\varphi^h_j = 0$ for $j \ne j^*$. The new portfolio satisfies the collateral constraint, pays $\bar y^h d_D - \bar\varphi^h_{j^*} j^* = w^h_D$ and $\bar y^h d_U - \bar\varphi^h_{j^*} j^* = w^h_U$, and by step 1 costs what the old one did. So $c^h$ stays affordable, and since utility depends only on consumption, it remains optimal. Summing over investors and using $\sum_h \varphi^h_j = 0$ gives

    $$\sum_h (\bar y^h - y^h)(d_U, d_D) - \sum_h \bar\varphi^h_{j^*} (j^*, j^*) = 0.$$

    As $(d_U, d_D)$ and $(j^*, j^*)$ are linearly independent, $\sum_h \bar y^h = \sum_h y^h$ and $\sum_h \bar\varphi^h_{j^*} = 0$, so markets clear.

Default may occur in equilibrium, but it is irrelevant: equilibrium allocations and prices are always those of an equilibrium without default. The potential for default still limits borrowing through the collateral constraint.

## Depends on

- [Two-period collateral economy with debt contracts](two-period-collateral-economy-with-debt-contracts.md)

## Proof depends on

- [Payoff cone of collateralized portfolios](payoff-cone-of-collateralized-portfolios.md)
- [State pricing of binomial collateral equilibria](state-pricing-of-binomial-collateral-equilibria.md)
- [Positivity of binomial collateral state prices](positivity-of-binomial-collateral-state-prices.md)

## Sources

- A. Fostel and J. Geanakoplos, "Leverage and default in binomial economies: a complete characterization", *Econometrica* 83(6):2191–2229, 2015, <https://doi.org/10.3982/ECTA11618>: Section 3.1 (the two-period model of debt: assets, investors, debt contracts, leverage (3), deliveries (6), the budget set and collateral equilibrium) and Section 3.2 (the Binomial No-Default Theorem with its proof, and the Binomial State Pricing Corollary). The source states the theorem for $0 < d_D < d_U$, its footnote 13 noting that the cases $d_D = 0$ and $d_D = d_U$ make trade in the contracts pointless; the proof's step 1 cites the source's Payoff Cone and State Pricing Lemmas.
