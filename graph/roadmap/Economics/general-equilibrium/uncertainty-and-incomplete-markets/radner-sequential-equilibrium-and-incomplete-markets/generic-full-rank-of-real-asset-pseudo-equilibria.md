# Generic full rank of real-asset pseudo-equilibria

Under the hypotheses below (smooth, strictly increasing, strictly concave utilities satisfying boundary Inada conditions), for an open dense set of strictly positive endowment profiles and real-asset structures whose complement has Lebesgue measure zero, every pseudo-equilibrium has a payoff matrix of full rank, so its subspace of income transfers is exactly the span of the asset payoffs.

Consider a [two-period GEI economy](incomplete-asset-market-gei-economy.md) with a finite nonempty set $I$ of consumers, $L \ge 1$ goods, a set $S$ of $|S| \ge 2$ states and $J$ general real assets with $1 \le J < |S|$, in which every utility $U_i$ is smooth, strictly increasing and strictly concave and satisfies boundary Inada conditions. Write $\omega = (\omega_i)_{i \in I}$ for the endowment profile and $A = (A_{s,j})_{s \in S, 1 \le j \le J}$, with $A_{s,j} \in \mathbb{R}^L$, for the real-asset structure, and $V(p_1)$ for the payoff matrix, with entries $V_{s,j}(p_1) = p_s \cdot A_{s,j}$.

**Theorem.** There is an open, dense subset $\Omega^*$ of the parameter space $\mathbb{R}_{++}^{|I| L (1+|S|)} \times \mathbb{R}^{|S| L J}$ whose complement has Lebesgue measure zero, such that for every $(\omega, A) \in \Omega^*$, every [pseudo-equilibrium](real-asset-pseudo-equilibrium.md) $(p^*, M^*, (x_i^*)_{i \in I})$ of the economy with endowments $\omega$ and assets $A$ has $\operatorname{rank} V(p_1^*) = J$, and so $M^* = \operatorname{im} V(p_1^*)$.

## Depends on

- [Two-period general equilibrium economy with incomplete asset markets](incomplete-asset-market-gei-economy.md)
- [Pseudo-equilibrium of a real-asset incomplete-markets economy](real-asset-pseudo-equilibrium.md)

## Proof depends on

- [Sard's theorem for maps into Euclidean space](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sard-s-theorem/sard-theorem.md)

## Expansion

A good expansion adds pages for:

- the parametric transversality theorem for smooth families of maps between smooth manifolds;
- the set of parameters $(\omega, A)$ admitting a pseudo-equilibrium with $\operatorname{rank} V(p_1^*) < J$, as a definition;
- properness of the projection from the set of pseudo-equilibria to the parameter space.

## Sources

- Darrell Duffie and Wayne Shafer, "Equilibrium in incomplete markets: I. A basic model of generic existence", *Journal of Mathematical Economics* 14(3):285–300, 1985, [doi:10.1016/0304-4068(85)90004-7](https://doi.org/10.1016/0304-4068(85)90004-7), Theorems 1–2 (pp. 288–298) (not read; unverified). The theorem above follows the formulation of part 2 of the theorem on the retired roadmap page `Economics/general-equilibrium/uncertainty-and-incomplete-markets/radner-sequential-equilibrium-and-incomplete-markets/duffie-shafer-generic-existence-of-gei-equilibrium` (atlas-lean commit adf12ef2541e, line 18), which credited that paper.
