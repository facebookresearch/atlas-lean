# Halfspace oracles and lifted targets in the regret reductions

The two reductions use a halfspace oracle: one for the game of linear losses,
the other for the cone to be approached.

The compact-target construction starts from a Blackwell game $(X,Y,u,S)$
with $S$ compact. Write $\kappa=\max_{s\in S}\|s\|_2$. The lifted payoff
is $u'(x,y)=(\kappa,u(x,y))$ and the lifted target is the cone

$$
S'=\{\alpha(\kappa,s):\alpha\ge 0,\ s\in S\}.
$$

The other normalization lifts a nonempty bounded convex set $B$ in a real
Hilbert space to height one. Write
$C_1(B)=\{\alpha(1,b):\alpha\ge 0,\ b\in B\}$ and
$\rho(B)=\sup_{b\in B}\|b\|$. For the last two tasks, write $R_T^*$ and
$D_T^*$ for the suprema of regret and distance over the respective input
sequences of length $T\ge1$.

## Expansion

- For every Blackwell game with compact convex action sets, show that response-satisfiability is equivalent to halfspace-satisfiability (Lemma 7).
- Construct the valid oracle of Lemma 15 for the game of linear losses: for a containing halfspace with nonzero outward normal $\alpha(\rho(K),x_H)$, $\alpha>0$, return $x_H\in K$, and for zero normal return any action.
- Establish the distance comparison in Lemma 14 for $z\notin S$, including $\kappa=0$: $\operatorname{dist}((\kappa,z),S')\le\operatorname{dist}(z,S)\le 2\operatorname{dist}((\kappa,z),S')$.
- Transfer the cone guarantee to the original target as in Corollary 18, with a valid oracle for the lifted game and the bound $D_T\le 2R_T/T$ for losses $f_t=-u'(x_t,y_t)$.
- Check the height-one comparison of the preprint's Lemma 4, with factor $1+\rho(B)$ in place of $2$ for the lift $C_1(B)$.
- For a nonempty closed bounded convex decision set $K$ in a real Hilbert space and losses in a nonempty bounded set, settle the bound $R_T^*/T\le(1+\rho(K))D_T^*$ for play against $(\langle f,x\rangle,-f)$ with target $C_1(K)^\circ$.
- For $d\ge 1$, take a nonempty closed bounded convex target $S\subseteq\{1\}\times\mathbb R^{d-1}$ and payoffs $u(x,y)$ in the same slice; given a valid halfspace oracle for $\operatorname{cone}(S)=\{\alpha s:\alpha\ge0,\ s\in S\}$, settle the cone strategy's bound $D_T^*\le(1+\rho(S))R_T^*/T$ with the suprema below.

For this last bound, fix the induced loss set $F=\{-u(x,y):x\in X,\ y\in Y\}$.
For the strategy $A$ and its online learner $L$ the two suprema are

$$
D_T^*=\sup_{y_{1:T}\in Y^T}D_T(A;y_{1:T}),
\qquad R_T^*=\sup_{f_{1:T}\in F^T}R_T(L;f_{1:T}).
$$

## Depends on

- [Compact subset](../../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Closed set](../../../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md)
- [Hilbert space](../../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Convex set](../../../../../Geometry/convex-geometry/convex-set.md)
- [Blackwell games and approachability of a target](blackwell-game-and-approachability.md)
- [Response-satisfiability and halfspace oracles](response-satisfiability-and-halfspace-oracles.md)
- [The distance to a set is 1-Lipschitz](../../../../../Topology/metric-spaces/distance-to-a-set.md)
- [Regret for online linear optimization on a compact convex set](online-linear-optimization-regret.md)
- [Negative polar cone](../../../../../Analysis/convex-analysis-and-variations/projections-regularization-and-variational-inequalities/moreau-decomposition/polar-cone.md)
- [Regret from an approachability strategy](regret-from-approachability.md)
- [Approaching a convex cone by online linear optimization](approaching-a-cone-from-regret.md)

## Proof depends on

- [A saddle point for a semicontinuous payoff](../../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/sion-s-minimax-theorem/a-saddle-point-for-a-semicontinuous-payoff.md) for the scalar biaffine payoff in Corollary 3.
- [Strict separation of disjoint closed and compact convex sets](strict-separation-closed-compact.md) for the reverse implication of Lemma 7.
- [Distance to a closed convex cone by polar directions](distance-to-a-cone-by-polar-directions.md)
- [Bipolar theorem for closed convex cones](../../../../../Analysis/convex-analysis-and-variations/projections-regularization-and-variational-inequalities/moreau-decomposition/polar-cone-polar-cone.md)

## Sources

- J. Abernethy, P. L. Bartlett and E. Hazan, [*Blackwell Approachability and No-Regret Learning are Equivalent*](https://proceedings.mlr.press/v19/abernethy11b/abernethy11b.pdf), COLT 2011, PMLR 19, §2.1, Corollary 3, p. 29, and §2.3, Lemma 7, p. 32, for the halfspace condition; §4.1, Lemma 14, p. 35, and §4.2, Algorithms 1 and 2, Lemma 15 and Corollary 18, pp. 37-39, for the oracle and the lifted target.
- J. Abernethy, P. L. Bartlett and E. Hazan, [*Blackwell Approachability and Low-Regret Learning are Equivalent*](https://arxiv.org/pdf/1011.1936v1), arXiv:1011.1936v1 (preprint), §§2.1 to 2.3, Definitions 2 to 4 and Lemmas 3 and 4, pp. 4-6; §3, Algorithms 1 and 2 and Propositions 1 and 2, pp. 6-7; Appendix A, pp. 13-14. These are the starting points for the height-one tasks, not a proof of the Hilbert-space worst-case bounds.
