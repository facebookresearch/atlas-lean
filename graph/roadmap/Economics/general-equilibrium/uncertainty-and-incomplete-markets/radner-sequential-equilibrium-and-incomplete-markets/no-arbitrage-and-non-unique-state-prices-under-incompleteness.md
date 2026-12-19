# No-arbitrage and non-unique state prices under market incompleteness

In any GEI equilibrium with strictly monotone preferences, absence of asset-market arbitrage yields strictly positive state prices $\pi$ that price the assets, $q^* = V(p_1^*)^\top \pi$, while market incompleteness leaves an $(|S| - \operatorname{rank} V)$-dimensional affine family of state prices so consumers' shadow prices need only agree on the marketed subspace.

Let $((p_0^*, p_1^*, q^*), (x_i^*, \theta_i^*)_{i \in I})$ be a [Radner sequential equilibrium](radner-sequential-equilibrium.md) of a [GEI economy](incomplete-asset-market-gei-economy.md) with strictly monotone differentiable utilities $U_i$ and interior allocation $x_i^* \gg 0$ satisfying $\nabla U_i(x_i^*) \gg 0$. For each consumer $i \in I$, let $\lambda_{i, 0} > 0$ and $\lambda_{i, s} > 0$ ($s \in S$) denote the strictly positive Karush–Kuhn–Tucker multipliers on consumer $i$'s date-0 and state-$s$ sequential budget constraints.

**Theorem.**

1. **No-arbitrage state prices:** There exists no portfolio $\theta \in \mathbb{R}^J$ with $-q^* \cdot \theta \ge 0$, $V(p_1^*)\theta \ge 0$, and $(-q^* \cdot \theta, V(p_1^*)\theta) \neq 0$ (no arbitrage); equivalently, there exists a strictly positive vector $\pi \in \mathbb{R}_{++}^{|S|}$ such that $q^* = V(p_1^*)^\top \pi$.
2. **Indeterminacy of personal state prices:** When $r = \operatorname{rank}(V(p_1^*)) < |S|$, the affine set $\{\pi \in \mathbb{R}_{++}^{|S|} : V(p_1^*)^\top \pi = q^*\}$ has dimension $|S| - r \ge 1$.
3. **Cokernel freedom of marginal valuations:** Each consumer $i$'s normalized shadow price vector $\pi_i = (\lambda_{i,s} / \lambda_{i,0})_{s \in S}$ in $\mathbb{R}_{++}^{|S|}$ satisfies $V(p_1^*)^\top \pi_i = q^*$, so for any consumers $i, j \in I$, $\pi_i - \pi_j \in \ker(V(p_1^*)^\top)$, which is a nontrivial subspace of dimension $|S| - r \ge 1$ whenever $r < |S|$.

**Proof sketch.** Any portfolio $\theta$ with $-q^* \cdot \theta \ge 0$, $V(p_1^*)\theta \ge 0$, and at least one strict inequality would relax every consumer's budget set with strict slack in at least one node, contradicting optimality under strict monotonicity. The one-period fundamental theorem of asset pricing, applied to the states $\{0\} \cup S$ with gains $g(j, 0) = -q_j^*$ and $g(j, s) = V_{s,j}(p_1^*)$, then gives $(\pi_0, \pi) \gg 0$ with $-\pi_0 q^* + V(p_1^*)^\top \pi = 0$; rescaling by $\pi_0$ gives $\pi \in \mathbb{R}_{++}^{|S|}$ with $V(p_1^*)^\top \pi = q^*$. Rank-nullity gives $\dim \ker(V(p_1^*)^\top) = |S| - r \ge 1$. The first-order KKT condition for consumer $i$'s unconstrained portfolio $\theta_i \in \mathbb{R}^J$ equates $\lambda_{i, 0} q^*$ to $V(p_1^*)^\top \lambda_{i, 1}$ (where $\lambda_{i, 1} = (\lambda_{i, s})_{s \in S}$), giving $V(p_1^*)^\top \pi_i = q^*$ and hence $\pi_i - \pi_j \in \ker(V(p_1^*)^\top)$.

## Depends on

- [Two-period general equilibrium economy with incomplete asset markets](incomplete-asset-market-gei-economy.md)
- [Radner equilibrium of plans, prices, and price expectations](radner-sequential-equilibrium.md)

## Proof depends on

- [One-period fundamental theorem of asset pricing](../../../../Probability/martingales/fundamental-theorem-of-asset-pricing/one-period-fundamental-theorem-asset-pri-2.md)
- [Karush–Kuhn–Tucker conditions for inequality constraints](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/karush-kuhn-tucker-inequality.md)

## Sources

- John D. Geanakoplos and Heraklis M. Polemarchakis, "Existence, regularity, and constrained suboptimality of competitive allocations when the asset market is incomplete", in *Uncertainty, Information, and Communication* (Essays in Honor of Kenneth J. Arrow, Vol. 3), Cambridge University Press, 1986, pp. 65–96, [doi:10.1017/CBO9780511983566.007](https://doi.org/10.1017/CBO9780511983566.007), Section 2 (pp. 70–74).
- Darrell Duffie and Wayne Shafer, "Equilibrium in incomplete markets: I. A basic model of generic existence", *Journal of Mathematical Economics* 14(3):285–300, 1985, [doi:10.1016/0304-4068(85)90004-7](https://doi.org/10.1016/0304-4068(85)90004-7), Section 1 (pp. 286–288).
