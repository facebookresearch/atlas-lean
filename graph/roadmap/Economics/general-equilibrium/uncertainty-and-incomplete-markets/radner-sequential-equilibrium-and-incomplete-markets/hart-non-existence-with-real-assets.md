# Hart's non-existence obstruction for real-asset incomplete markets

In a GEI economy with real assets delivering commodity bundles, the asset payoff matrix $V(p_1)$ can drop rank at candidate spot prices, causing the marketed income subspace to jump discontinuously and destroying existence of a Radner equilibrium.

Consider a [two-period GEI economy](incomplete-asset-market-gei-economy.md) with $L = 2$ physical goods per state, $|S| = 2$ date-1 states, and $J = 2$ real assets delivering commodity bundles $A_{s,j} \in \mathbb{R}^2$.

**Theorem (Hart 1975).** There exists a two-period GEI economy with $L = 2$ goods, $|S| = 2$ states, $J = 2$ real assets, and smooth, strictly increasing, strictly concave consumer utilities with strictly positive endowments that possesses **no** [Radner sequential equilibrium](radner-sequential-equilibrium.md).

**Proof sketch.** In Hart's example, asset $1$ delivers $(1, 0)$ in both states and asset $2$ delivers $(0, 1)$ in both states, so the $2 \times 2$ payoff matrix is $V(p_1) = [p_{s, k}]$. Whenever date-1 relative spot prices differ across states ($p_{1,1}/p_{1,2} \neq p_{2,1}/p_{2,2}$), $V(p_1)$ has rank $2$ and markets are complete; whenever relative prices equalize across states ($p_{1,1}/p_{1,2} = p_{2,1}/p_{2,2}$), $\operatorname{rank}(V(p_1))$ drops to $1$. Hart chooses preferences and endowments whose unique complete-markets equilibrium has equal relative prices across states, while at rank $1$ spot markets cannot clear at equal relative prices; thus the marketed subspace jumps discontinuously at the sole candidate price ratio, leaving no Radner equilibrium.

## Depends on

- [Two-period general equilibrium economy with incomplete asset markets](incomplete-asset-market-gei-economy.md)
- [Radner equilibrium of plans, prices, and price expectations](radner-sequential-equilibrium.md)

## Proof depends on

- [Radner equilibrium of plans, prices, and price expectations](radner-sequential-equilibrium.md)

## Sources

- Oliver D. Hart, "On the optimality of equilibrium when the market structure is incomplete", *Journal of Economic Theory* 11(3):418–443, 1975, [doi:10.1016/0022-0531(75)90028-9](https://doi.org/10.1016/0022-0531(75)90028-9), Section 4 (Example of non-existence, pp. 433–439).
- Darrell Duffie and Wayne Shafer, "Equilibrium in incomplete markets: I. A basic model of generic existence", *Journal of Mathematical Economics* 14(3):285–300, 1985, [doi:10.1016/0304-4068(85)90004-7](https://doi.org/10.1016/0304-4068(85)90004-7), Section 1 (p. 286).
