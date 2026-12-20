# Pseudo-equilibrium of a real-asset incomplete-markets economy

A pseudo-equilibrium replaces the span of the asset payoffs by a fixed $J$-dimensional subspace of state-contingent income transfers that contains it, so that consumers face one present-value budget and a transfer constraint, and no asset prices appear.

Consider a [two-period GEI economy](incomplete-asset-market-gei-economy.md) with a finite nonempty set $I$ of consumers, consumption sets $X_i$, utilities $U_i$ and endowments $\omega_i$, $L \ge 1$ goods, a set $S$ of $|S| \ge 2$ states, and $J$ general real assets with $1 \le J < |S|$: asset $j$ delivers the bundle $A_{s,j} \in \mathbb{R}^L$ in state $s$, and $V(p_1) \in \mathbb{R}^{|S| \times J}$ is the payoff matrix with entries $V_{s,j}(p_1) = p_s \cdot A_{s,j}$. Write $\Delta_{++}^{L(1+|S|) - 1}$ for the set of price vectors $p = (p_0, p_1) = (p_0, (p_s)_{s \in S}) \in \mathbb{R}^{L(1+|S|)}$ with every entry strictly positive and entries summing to $1$, and $\operatorname{Gr}(J, \mathbb{R}^{|S|})$ for the [real Grassmannian](../../../../Geometry/differential-geometry/differentiable-manifolds/standard-examples/smooth-structure-on-grassmannians/real-grassmannian.md) of $J$-dimensional linear subspaces of $\mathbb{R}^{|S|}$. For $p \in \Delta_{++}^{L(1+|S|) - 1}$ and a plan $x_i = (x_{i,0}, (x_{i,s})_{s \in S}) \in X_i$, the state-transfer vector of $x_i$ is

$$
\tau_i(p, x_i) = \big(p_s \cdot (x_{i,s} - \omega_{i,s})\big)_{s \in S} \in \mathbb{R}^{|S|}.
$$

A **pseudo-equilibrium** is a tuple $(p^*, M^*, (x_i^*)_{i \in I})$ with prices $p^* = (p_0^*, p_1^*) \in \Delta_{++}^{L(1+|S|) - 1}$, a subspace $M^* \in \operatorname{Gr}(J, \mathbb{R}^{|S|})$ with $\operatorname{im} V(p_1^*) \subseteq M^*$, and plans $x_i^* \in X_i$, such that:

1. for every consumer $i \in I$, the plan $x_i^*$ lies in the set $B_i(p^*, M^*)$ of plans $x_i \in X_i$ with $\tau_i(p^*, x_i) \in M^*$ and

    $$
    p_0^* \cdot (x_{i,0} - \omega_{i,0}) + \sum_{s \in S} p_s^* \cdot (x_{i,s} - \omega_{i,s}) \le 0,
    $$

    and $U_i(x_i^*) \ge U_i(x_i)$ for every $x_i \in B_i(p^*, M^*)$;
2. commodity markets clear at every node: $\sum_{i \in I} x_{i,n}^* = \sum_{i \in I} \omega_{i,n}$ for $n \in \{0\} \cup S$.

The prices $p^*$ are present-value prices: state prices are absorbed into $p_1^*$.

## Depends on

- [Two-period general equilibrium economy with incomplete asset markets](incomplete-asset-market-gei-economy.md)
- [Real Grassmannian](../../../../Geometry/differential-geometry/differentiable-manifolds/standard-examples/smooth-structure-on-grassmannians/real-grassmannian.md)

## Proof depends on

None.

## Sources

- Darrell Duffie and Wayne Shafer, "Equilibrium in incomplete markets: I. A basic model of generic existence", *Journal of Mathematical Economics* 14(3):285–300, 1985, [doi:10.1016/0304-4068(85)90004-7](https://doi.org/10.1016/0304-4068(85)90004-7), Theorems 1–2 (pp. 288–298) (not read; unverified). The definition above follows the formulation of the pseudo-equilibrium on the retired roadmap page `Economics/general-equilibrium/uncertainty-and-incomplete-markets/radner-sequential-equilibrium-and-incomplete-markets/duffie-shafer-generic-existence-of-gei-equilibrium` (atlas-lean commit adf12ef2541e, lines 5–13), which credited that paper.
