# General binomial no-default theorem

Let $\bigl((q, p, \pi), (z^h, c^h, y^h, \varphi^h)_{h \in H}\bigr)$ be a collateral equilibrium of a binomial [general binomial collateral economy](general-binomial-collateral-economy.md), in which every $s \in S \setminus S_T$ has successors $S(s) = \{sU, sD\}$. As the source's theorem requires, all assets are financial assets and every contract is a one-period contract; in that model both hold by definition. For $s \in S \setminus S_T$, an asset $k$ and a contract $j \in J^k_s$, write the collateral values and the scale of the max min promise as

$$V_{sU} = p_{sU k} + q_{sU} \cdot d^k_{sU}, \qquad V_{sD} = p_{sD k} + q_{sD} \cdot d^k_{sD},$$

$$\bar\lambda(j) = \max\bigl\{\lambda \ge 0 : \lambda\, (q_{sU} \cdot j_{sU},\ q_{sD} \cdot j_{sD}) \le (V_{sU}, V_{sD})\bigr\}.$$

The *max min promise* of $j$ is $(\bar\lambda(j)\, j_{sU}, \bar\lambda(j)\, j_{sD})$: the largest multiple of $j$'s promise that never defaults.

**Theorem.** Suppose that for every $s \in S \setminus S_T$, every asset $k$ and every $j \in J^k_s$, a contract in $J^k_s$ with the max min promise of $j$ is available. Then there are asset holdings $\bar y^h$ and trades $\bar\varphi^h$ such that

$$\bigl((q, p, \pi), (z^h, c^h, \bar y^h, \bar\varphi^h)_{h \in H}\bigr)$$

is a collateral equilibrium, with the same prices, production and consumption, in which only max min contracts are traded.

The source proves this by reduction to the two-state case, one state, one asset and one ray of promises at a time. This page states the theorem only.

## Depends on

- [General binomial collateral economy](general-binomial-collateral-economy.md)

## Proof depends on

- [Binomial no-default theorem](binomial-no-default-theorem.md)
- [Payoff cone of collateralized portfolios](payoff-cone-of-collateralized-portfolios.md)
- [State pricing of binomial collateral equilibria](state-pricing-of-binomial-collateral-equilibria.md)
- [Positivity of binomial collateral state prices](positivity-of-binomial-collateral-state-prices.md)

## Proof sketch

A proof must write out every step of the source's sketch:

1. *Rays.* For each $s \in S \setminus S_T$ and asset $k$, partition $J^k_s$ by the ray $(\mu_i, \nu_i)$ of norm $1$ on which $(q_{sU} \cdot j_{sU}, q_{sD} \cdot j_{sD})$ lies.
2. *Sub-portfolios.* For each investor, form the sub-portfolio of trades on one ray, with $\sum_{j} \max\{0, \varphi^h_j\}$ units of $k$ as its collateral.
3. *Payoffs.* Compute the sub-portfolio's payoffs from the deliveries $\delta_{s'}(j)$.
4. *Three cases.* Compare $\mu_i / \nu_i$ with $V_{sU} / V_{sD}$, using the same ratio in both comparisons.
    - If $\mu_i / \nu_i$ is smaller, apply the two-state construction with the Arrow $U$ security, formed from asset $k$ and the max min contract on that ray.
    - If it is larger, apply it with the Arrow $D$ security.
    - If they are equal, contract and asset are perfect substitutes, and the trades can be removed.
5. *Equilibrium check.* Verify that the replaced sub-portfolios satisfy the multi-good, multi-period budget constraints state by state, that the collateral constraints hold, and that the market clearing conditions are preserved, including asset clearing in later states, where the carried holdings $y^h_s$ change.

Each step needs the state-price argument of the two-state lemma, adapted to the values $V_{s'}$ in place of dividends.

## Sources

- A. Fostel and J. Geanakoplos, "Leverage and default in binomial economies: a complete characterization", *Econometrica* 83(6):2191–2229, 2015, <https://doi.org/10.3982/ECTA11618>: Section 4.2, the Binomial No-Default Theorem for binomial trees and its proof sketch, pp. 2218–2220.
