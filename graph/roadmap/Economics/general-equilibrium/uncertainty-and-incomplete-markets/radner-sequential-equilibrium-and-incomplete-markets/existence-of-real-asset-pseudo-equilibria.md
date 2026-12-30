# Existence of pseudo-equilibria in real-asset incomplete-markets economies

Under the hypotheses below (smooth, strictly increasing, strictly concave utilities satisfying boundary Inada conditions), a real-asset incomplete-markets economy has a pseudo-equilibrium for every strictly positive endowment profile and every real-asset structure.

Consider a [two-period GEI economy](incomplete-asset-market-gei-economy.md) with a finite nonempty set $I$ of consumers, $L \ge 1$ goods, a set $S$ of $|S| \ge 2$ states and $J$ general real assets with $1 \le J < |S|$, in which every utility $U_i$ is smooth, strictly increasing and strictly concave and satisfies boundary Inada conditions. Write $\omega = (\omega_i)_{i \in I}$ for the endowment profile and $A = (A_{s,j})_{s \in S, 1 \le j \le J}$, with $A_{s,j} \in \mathbb{R}^L$, for the real-asset structure.

**Theorem.** For every endowment profile $\omega \in \mathbb{R}_{++}^{|I| L (1+|S|)}$ and every real-asset structure $A \in \mathbb{R}^{|S| L J}$, the economy with endowments $\omega$ and assets $A$ has a [pseudo-equilibrium](real-asset-pseudo-equilibrium.md) $(p^*, M^*, (x_i^*)_{i \in I})$.

## Depends on

- [Two-period general equilibrium economy with incomplete asset markets](incomplete-asset-market-gei-economy.md)
- [Pseudo-equilibrium of a real-asset incomplete-markets economy](real-asset-pseudo-equilibrium.md)

## Proof depends on

- [Real Grassmannian](../../../../Geometry/differential-geometry/differentiable-manifolds/standard-examples/smooth-structure-on-grassmannians/real-grassmannian.md)

## Expansion

A good expansion adds pages for:

- the mod 2 degree of a proper smooth map between smooth manifolds of the same dimension, and its homotopy invariance;
- the extended excess-demand map of the economy on $\Delta_{++}^{L(1+|S|) - 1} \times \operatorname{Gr}(J, \mathbb{R}^{|S|})$, as a definition;
- the mod 2 degree of that map.

## Sources

- Darrell Duffie and Wayne Shafer, "Equilibrium in incomplete markets: I. A basic model of generic existence", *Journal of Mathematical Economics* 14(3):285–300, 1985, [doi:10.1016/0304-4068(85)90004-7](https://doi.org/10.1016/0304-4068(85)90004-7), Theorems 1–2 (pp. 288–298) (not read; unverified). The theorem above follows the formulation of part 1 of the theorem on the retired roadmap page `Economics/general-equilibrium/uncertainty-and-incomplete-markets/radner-sequential-equilibrium-and-incomplete-markets/duffie-shafer-generic-existence-of-gei-equilibrium` (atlas-lean commit adf12ef2541e, line 17), which credited that paper.
