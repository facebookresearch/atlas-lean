# Duffie–Shafer generic existence of real-asset incomplete-markets equilibrium

Despite Hart's non-existence counterexample, a Radner sequential equilibrium with real assets exists for an open dense full-measure set of endowments and asset payoff structures via pseudo-equilibria on the Grassmannian of marketed subspaces.

Consider a [two-period GEI economy](incomplete-asset-market-gei-economy.md) with $L \ge 1$ goods, $|S| \ge 2$ states, $1 \le J < |S|$ real assets, and smooth, strictly increasing, strictly concave utilities satisfying boundary Inada conditions. A **pseudo-equilibrium** is a tuple $((p_0^*, p_1^*, M^*), (x_i^*)_{i \in I})$ with unit-simplex-normalized contingent spot prices $p^* = (p_0^*, p_1^*) \in \Delta_{++}^{L(1+|S|) - 1}$ (absorbing state prices into $p_1^*$), a $J$-dimensional subspace $M^* \in \operatorname{Gr}(J, \mathbb{R}^{|S|})$ (a point of the [real Grassmannian](../../../../Geometry/differential-topology/smooth-structure-on-grassmannians/real-grassmannian.md)) satisfying $\operatorname{im} V(p_1^*) \subseteq M^*$, and consumption plans $x_i^*$ such that:

1. each consumer $i$ maximizes $U_i(x_i)$ over $x_i \in X_i$ with state-transfer vector $\tau_i = (p_s^* \cdot (x_{i,s} - \omega_{i,s}))_{s \in S} \in M^*$ and single present-value budget constraint

    $$
    p_0^* \cdot (x_{i,0} - \omega_{i,0}) + \sum_{s \in S} p_s^* \cdot (x_{i,s} - \omega_{i,s}) \le 0;
    $$

2. commodity markets clear in every node: $\sum_{i \in I} x_{i,n}^* = \sum_{i \in I} \omega_{i,n}$ for $n \in \{0\} \cup S$.

**Theorem (Duffie–Shafer 1985).**

1. For every endowment profile $\omega \in \mathbb{R}_{++}^{|I| L(1+|S|)}$ and real-asset structure $A \in \mathbb{R}^{|S| L J}$, there exists a pseudo-equilibrium $((p_0^*, p_1^*, M^*), x^*)$.
2. There exists an open, dense, full-Lebesgue-measure subset $\Omega^*$ of the parameter space $\mathbb{R}_{++}^{|I| L(1+|S|)} \times \mathbb{R}^{|S| L J}$ such that for every $(\omega, A) \in \Omega^*$, every pseudo-equilibrium has $\operatorname{rank}(V(p_1^*)) = J$ (so $M^* = \operatorname{im} V(p_1^*)$) and therefore defines a true [Radner sequential equilibrium](radner-sequential-equilibrium.md).

## Depends on

- [Two-period general equilibrium economy with incomplete asset markets](incomplete-asset-market-gei-economy.md)
- [Radner equilibrium of plans, prices, and price expectations](radner-sequential-equilibrium.md)
- [Real Grassmannian](../../../../Geometry/differential-topology/smooth-structure-on-grassmannians/real-grassmannian.md)

## Proof depends on

- [Radner equilibrium of plans, prices, and price expectations](radner-sequential-equilibrium.md)
- [Real Grassmannian](../../../../Geometry/differential-topology/smooth-structure-on-grassmannians/real-grassmannian.md)

## Expansion

Decomposing Duffie and Shafer's generic existence proof into self-contained steps requires:

- **Grassmannian pseudo-equilibrium existence:** computing the mod-2 topological degree of the extended excess-demand map on the smooth manifold of normalized spot prices and $J$-planes $\operatorname{Gr}(J, \mathbb{R}^{|S|})$ to prove a pseudo-equilibrium exists for every $(\omega, A)$.
- **Transversality and properness:** proving via parametric transversality and Sard's theorem that the singular parameter set admitting a pseudo-equilibrium with $\operatorname{rank}(V(p_1)) < J$ has Lebesgue measure zero, and using properness of the projection map to show its complement $\Omega^*$ is open and dense.

## Sources

- Darrell Duffie and Wayne Shafer, "Equilibrium in incomplete markets: I. A basic model of generic existence", *Journal of Mathematical Economics* 14(3):285–300, 1985, [doi:10.1016/0304-4068(85)90004-7](https://doi.org/10.1016/0304-4068(85)90004-7), Theorems 1–2 (pp. 288–298).
- John D. Geanakoplos and Heraklis M. Polemarchakis, "Existence, regularity, and constrained suboptimality of competitive allocations when the asset market is incomplete", in *Uncertainty, Information, and Communication* (Essays in Honor of Kenneth J. Arrow, Vol. 3), Cambridge University Press, 1986, pp. 65–96, [doi:10.1017/CBO9780511983566.007](https://doi.org/10.1017/CBO9780511983566.007), Section 3 (generic existence for numeraire assets, pp. 74–80).
