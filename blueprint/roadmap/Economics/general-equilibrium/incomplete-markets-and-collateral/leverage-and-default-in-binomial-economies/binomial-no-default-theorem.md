# Binomial no-default theorem

In a binomial [two-period collateral economy with debt contracts](two-period-collateral-economy-with-debt-contracts.md), with the states labelled so that $0 < d_D < d_U$, as the source assumes, so that the max min contract is $j^* = \min\{d_U, d_D\} = d_D$, suppose that $j^*$ belongs to $J$, and let $\bigl((p, \pi), (c^h, y^h, \varphi^h)_{h \in H}\bigr)$ be a collateral equilibrium.

**Theorem.** There are $\bar y^h \ge 0$ and $\bar\varphi^h \in \mathbb{R}^J$ with $\bar\varphi^h_j = 0$ for every $j \ne j^*$ such that $\bigl((p, \pi), (c^h, \bar y^h, \bar\varphi^h)_{h \in H}\bigr)$ is a collateral equilibrium. In it only the contract $j^*$, which never defaults, is traded, and prices and consumptions are those of the given equilibrium.

**Proof.** Let $w^h = y^h (d_U, d_D) - \sum_j \varphi^h_j \bigl(\min\{j, d_U\}, \min\{j, d_D\}\bigr)$ be the net payoff of investor $h$'s portfolio.

1. *Payoff cone.* Each holding — the asset, a bought contract, or the asset held as collateral against a sold contract — pays at least as much in state $U$ as in state $D$, and nothing negative in either. Hence $w^h$ lies in the cone spanned by $(d_U - j^*, 0)$, the asset bought with the contract $j^*$ sold against it, and $(j^*, j^*)$; so $w^h_U \ge w^h_D \ge 0$.
2. *State prices.* Since $d_U > d_D$, there are unique $a, b$ with $p = a d_U + b d_D$ and $\pi_{j^*} = (a + b) j^*$. For a contract $j$ traded in positive amounts, $\pi_j = a \min\{d_U, j\} + b \min\{j^*, j\}$. The bound $\le$ holds because buyers could buy the same deliveries as a nonnegative combination of the two spanning payoffs, priced by $a$ and $b$. For $j \le j^*$ the bound $\ge$ holds because sellers could instead sell $j/j^*$ units of $j^*$, which needs less collateral. For $j > j^*$, where it suffices to take $j \le d_U$, sellers of $j$ holding the collateral buy the payoff $(d_U - j, 0)$ at the net cost $p - \pi_j$, which optimization bounds by $a(d_U - j)$. So every equilibrium portfolio costs $a w^h_U + b w^h_D$.
3. *Construction.* Put $\bar y^h = (w^h_U - w^h_D)/(d_U - d_D) \ge 0$ and $\bar\varphi^h_{j^*} = \bar y^h - w^h_D / j^* \le \bar y^h$, with $\bar\varphi^h_j = 0$ for $j \ne j^*$. The new portfolio satisfies the collateral constraint, pays $\bar y^h d_D - \bar\varphi^h_{j^*} j^* = w^h_D$ and $\bar y^h d_U - \bar\varphi^h_{j^*} j^* = w^h_U$, and by step 2 costs what the old one did. So $c^h$ stays affordable, and since utility depends only on consumption, it remains optimal. Summing over investors and using $\sum_h \varphi^h_j = 0$ gives $\sum_h (\bar y^h - y^h)(d_U, d_D) - \sum_h \bar\varphi^h_{j^*} (j^*, j^*) = 0$. As $(d_U, d_D)$ and $(j^*, j^*)$ are linearly independent, $\sum_h \bar y^h = \sum_h y^h$ and $\sum_h \bar\varphi^h_{j^*} = 0$, so markets clear.

Default may occur in equilibrium, but it is irrelevant: equilibrium allocations and prices are always those of an equilibrium without default. The potential for default still limits borrowing through the collateral constraint.

## Depends on

- [Two-period collateral economy with debt contracts](two-period-collateral-economy-with-debt-contracts.md)

## Proof depends on

None.

## Sources

- A. Fostel and J. Geanakoplos, "Leverage and default in binomial economies: a complete characterization", *Econometrica* 83(6):2191–2229, 2015, <https://doi.org/10.3982/ECTA11618>: Section 3.1 (the two-period model of debt: assets, investors, debt contracts, leverage (3), deliveries (6), the budget set and collateral equilibrium) and Section 3.2 (the Binomial No-Default Theorem with its proof, and the Binomial State Pricing Corollary). The source states the theorem for $0 < d_D < d_U$, its footnote 13 noting that the cases $d_D = 0$ and $d_D = d_U$ make trade in the contracts pointless; the proof's step 2 is its Payoff Cone and State Pricing Lemmas.
