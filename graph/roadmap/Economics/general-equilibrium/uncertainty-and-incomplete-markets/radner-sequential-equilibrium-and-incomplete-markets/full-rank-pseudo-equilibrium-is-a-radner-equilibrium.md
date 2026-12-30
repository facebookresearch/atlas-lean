# A full-rank pseudo-equilibrium defines a Radner equilibrium

When every utility is monotone and the payoff matrix of a pseudo-equilibrium has full column rank, pricing each asset at the sum of its state payoffs and giving each consumer the unique portfolio that replicates their transfers turns it into a Radner sequential equilibrium.

Consider a [two-period GEI economy](incomplete-asset-market-gei-economy.md) with a finite nonempty set $I$ of consumers, consumption sets $X_i = \mathbb{R}_+^{L(1+|S|)}$, $L \ge 1$ goods, a set $S$ of $|S| \ge 2$ states and $J$ general real assets with $1 \le J < |S|$, with payoff matrix $V(p_1)$, $V_{s,j}(p_1) = p_s \cdot A_{s,j}$. Suppose that every utility $U_i$ is monotone: $U_i(x) \le U_i(y)$ whenever $x, y \in X_i$ and $x \le y$ coordinatewise.

**Theorem.** Let $(p^*, M^*, (x_i^*)_{i \in I})$, with $p^* = (p_0^*, p_1^*)$, be a [pseudo-equilibrium](real-asset-pseudo-equilibrium.md) with $\operatorname{rank} V(p_1^*) = J$. Then $M^* = \operatorname{im} V(p_1^*)$, and for every $i \in I$ there is exactly one $\theta_i^* \in \mathbb{R}^J$ with

$$
V(p_1^*) \, \theta_i^* = \big(p_s^* \cdot (x_{i,s}^* - \omega_{i,s})\big)_{s \in S}.
$$

With the asset prices $q^* \in \mathbb{R}^J$, $q_j^* = \sum_{s \in S} V_{s,j}(p_1^*)$, the tuple $((p_0^*, p_1^*, q^*), (x_i^*, \theta_i^*)_{i \in I})$ is a [Radner sequential equilibrium](radner-sequential-equilibrium.md).

## Depends on

- [Two-period general equilibrium economy with incomplete asset markets](incomplete-asset-market-gei-economy.md)
- [Pseudo-equilibrium of a real-asset incomplete-markets economy](real-asset-pseudo-equilibrium.md)
- [Radner equilibrium of plans, prices, and price expectations](radner-sequential-equilibrium.md)

## Proof depends on

None.

## Expansion

The result is derived here, with no source settling it. A good expansion states it in Lean once the pseudo-equilibrium and the Radner sequential equilibrium are defined there; it needs no further pages.

## Sources

- Darrell Duffie and Wayne Shafer, "Equilibrium in incomplete markets: I. A basic model of generic existence", *Journal of Mathematical Economics* 14(3):285–300, 1985, [doi:10.1016/0304-4068(85)90004-7](https://doi.org/10.1016/0304-4068(85)90004-7), Theorems 1–2 (pp. 288–298) (not read; unverified). Credited only for the pseudo-equilibrium and its present-value price normalisation, as formulated on the retired roadmap page `Economics/general-equilibrium/uncertainty-and-incomplete-markets/radner-sequential-equilibrium-and-incomplete-markets/duffie-shafer-generic-existence-of-gei-equilibrium` (atlas-lean commit adf12ef2541e, lines 5–13), which credited that paper. The Radner sequential equilibrium and the economy are as on their own pages. The result above is derived here.
