# Regret from an approachability strategy

Let $K\subseteq\mathbb R^d$ be nonempty, compact and convex with
$\kappa=\max_{x\in K}\|x\|_2>0$. Take $X=K$ and the opposing action set
$Y=\{f\in\mathbb R^d:\|f\|_2\le1\}$. The game of linear losses has payoff
and target in $\mathbb R^{d+1}$ given by

$$
u(x,f)=\left(\frac{\langle f,x\rangle}{\kappa},-f\right),
\qquad S=C^\circ,\qquad
C=\{\alpha(\kappa,x):\alpha\ge 0,\ x\in K\}.
$$

Give the approachability algorithm $A$ for this game a valid halfspace oracle.

The online learner $L$ uses the action returned by $A$ on the past losses:
$x_t=L(f_1,\ldots,f_{t-1})=A(f_1,\ldots,f_{t-1})$. For every such $A$,
every $T\ge 1$ and every sequence with $\|f_t\|_2\le 1$,

$$
\frac{R_T(L;f_{1:T})}{T}\le 2\kappa\,D_T(A;f_{1:T}).
$$

## Depends on

- [Compact subset](../../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Convex set](../../../../../Geometry/convex-geometry/convex-set.md)
- [Closed unit ball of $\mathbb{R}^n$](../../../../../Analysis/function-spaces/radial-sobolev-embedding/closed-unit-ball.md)
- [Blackwell games and approachability of a target](blackwell-game-and-approachability.md)
- [Response-satisfiability and halfspace oracles](response-satisfiability-and-halfspace-oracles.md)
- [Regret for online linear optimization on a compact convex set](online-linear-optimization-regret.md)
- [Negative polar cone](../../../../../Analysis/convex-analysis-and-variations/projections-regularization-and-variational-inequalities/moreau-decomposition/polar-cone.md)

## Proof depends on

- [Distance to a closed convex cone by polar directions](distance-to-a-cone-by-polar-directions.md)
- [Bipolar theorem for closed convex cones](../../../../../Analysis/convex-analysis-and-variations/projections-regularization-and-variational-inequalities/moreau-decomposition/polar-cone-polar-cone.md)

## Sources

- J. Abernethy, P. L. Bartlett and E. Hazan, [*Blackwell Approachability and No-Regret Learning are Equivalent*](https://proceedings.mlr.press/v19/abernethy11b/abernethy11b.pdf), COLT 2011, PMLR 19, §4.2, Algorithm 1 and Theorem 16, pp. 37-38, including equation (8).
