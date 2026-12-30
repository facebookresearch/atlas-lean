# Existence of pseudo-equilibria in real-asset incomplete-markets economies

Under the hypotheses below (smooth, strictly increasing, strictly concave utilities satisfying boundary Inada conditions), a real-asset incomplete-markets economy has a pseudo-equilibrium for every strictly positive endowment profile and every real-asset structure.

Consider a [two-period GEI economy](incomplete-asset-market-gei-economy.md) with a finite nonempty set $I$ of consumers, $L \ge 1$ goods, a set $S$ of $|S| \ge 2$ states and $J$ general real assets with $1 \le J < |S|$, in which every utility $U_i$ is smooth, strictly increasing and strictly concave and satisfies boundary Inada conditions. Write $\omega = (\omega_i)_{i \in I}$ for the endowment profile and $A = (A_{s,j})_{s \in S, 1 \le j \le J}$, with $A_{s,j} \in \mathbb{R}^L$, for the real-asset structure.

**Theorem.** For every endowment profile $\omega \in \mathbb{R}_{++}^{|I| L (1+|S|)}$ and every real-asset structure $A \in \mathbb{R}^{|S| L J}$, the economy with endowments $\omega$ and assets $A$ has a [pseudo-equilibrium](real-asset-pseudo-equilibrium.md) $(p^*, M^*, (x_i^*)_{i \in I})$.

## Depends on

- [Two-period general equilibrium economy with incomplete asset markets](incomplete-asset-market-gei-economy.md)
- [Pseudo-equilibrium of a real-asset incomplete-markets economy](real-asset-pseudo-equilibrium.md)

## Proof depends on

- [Extended excess demand with a transfer plane](extended-excess-demand-with-a-transfer-plane.md)
- [Degree one for extended excess demand](degree-one-for-extended-excess-demand.md): a zero gives a pseudo-equilibrium by market clearing.
- [Mod two degree of a proper map to Euclidean space](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/mod-two-degree-for-a-proper-map-to-euclidean-space.md): nonzero degree gives a zero even for continuous demand.
- [Real Grassmannian](../../../../Geometry/differential-geometry/differentiable-manifolds/standard-examples/smooth-structure-on-grassmannians/real-grassmannian.md)

## Expansion

Check the boundary assumptions in Duffie and Shafer, Theorems 1–2. The degree argument
linked above uses continuity on the entire closed consumption orthant, strict increase
in each good and strict concavity. If smoothness is required only on the interior,
verify continuity at boundary bundles separately or supply a replacement argument.

## Sources

- Darrell Duffie and Wayne Shafer, "Equilibrium in incomplete markets: I. A basic model of generic existence", *Journal of Mathematical Economics* 14(3):285–300, 1985, [doi:10.1016/0304-4068(85)90004-7](https://doi.org/10.1016/0304-4068(85)90004-7), Theorems 1–2 (pp. 288–298) (not read; unverified). The theorem above follows the formulation of part 1 of the theorem on the retired roadmap page `Economics/general-equilibrium/uncertainty-and-incomplete-markets/radner-sequential-equilibrium-and-incomplete-markets/duffie-shafer-generic-existence-of-gei-equilibrium` (atlas-lean commit adf12ef2541e, line 17), which credited that paper.
