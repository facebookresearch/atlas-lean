# Duffie–Shafer generic existence of real-asset incomplete-markets equilibrium

Under the hypotheses below (smooth, strictly increasing, strictly concave utilities satisfying boundary Inada conditions), and despite [Hart's non-existence obstruction](hart-non-existence-with-real-assets.md), a Radner sequential equilibrium with real assets exists for an open dense set of strictly positive endowment profiles and real-asset structures whose complement has Lebesgue measure zero.

Consider a [two-period GEI economy](incomplete-asset-market-gei-economy.md) with a finite nonempty set $I$ of consumers, $L \ge 1$ goods, a set $S$ of $|S| \ge 2$ states and $J$ general real assets with $1 \le J < |S|$, in which every utility $U_i$ is smooth, strictly increasing and strictly concave and satisfies boundary Inada conditions. Write $\omega = (\omega_i)_{i \in I}$ for the endowment profile and $A = (A_{s,j})_{s \in S, 1 \le j \le J}$, with $A_{s,j} \in \mathbb{R}^L$, for the real-asset structure.

**Theorem.** There is an open, dense subset $\Omega^*$ of the parameter space $\mathbb{R}_{++}^{|I| L (1+|S|)} \times \mathbb{R}^{|S| L J}$ whose complement has Lebesgue measure zero, such that for every $(\omega, A) \in \Omega^*$ the economy with endowments $\omega$ and assets $A$ has a [Radner sequential equilibrium](radner-sequential-equilibrium.md).

## Depends on

- [Two-period general equilibrium economy with incomplete asset markets](incomplete-asset-market-gei-economy.md)
- [Radner equilibrium of plans, prices, and price expectations](radner-sequential-equilibrium.md)

## Proof depends on

- [Existence of pseudo-equilibria in real-asset incomplete-markets economies](existence-of-real-asset-pseudo-equilibria.md)
- [Generic full rank of real-asset pseudo-equilibria](generic-full-rank-of-real-asset-pseudo-equilibria.md)
- [A full-rank pseudo-equilibrium defines a Radner equilibrium](full-rank-pseudo-equilibrium-is-a-radner-equilibrium.md)

## Sources

- Darrell Duffie and Wayne Shafer, "Equilibrium in incomplete markets: I. A basic model of generic existence", *Journal of Mathematical Economics* 14(3):285–300, 1985, [doi:10.1016/0304-4068(85)90004-7](https://doi.org/10.1016/0304-4068(85)90004-7), Theorems 1–2 (pp. 288–298) (not read; unverified). The theorem above follows the formulation in the opening sentence of the retired roadmap page `Economics/general-equilibrium/uncertainty-and-incomplete-markets/radner-sequential-equilibrium-and-incomplete-markets/duffie-shafer-generic-existence-of-gei-equilibrium` (atlas-lean commit adf12ef2541e, line 3), which credited that paper.
