# Approaching a convex cone by online linear optimization

In a Blackwell game $(X,Y,u,S)$ suppose the target $S\subseteq\mathbb R^d$
is a nonempty closed convex cone and $O$ is a valid halfspace oracle. Let $L$
be any online linear optimization algorithm on
$K=\{\theta\in S^\circ:\|\theta\|_2\le 1\}$, using the negative polar of $S$.

On round $t$ the strategy $A$ first queries $L$ for
$\theta_t=L(f_1,\ldots,f_{t-1})$. It plays $x_t=O(H_t)$ for
$H_t=\{z:\langle\theta_t,z\rangle\le 0\}$. After observing $y_t$ it feeds
$f_t=-u(x_t,y_t)$ to $L$. For every $T\ge 1$ and $y_{1:T}\in Y^T$,

$$
D_T(A;y_{1:T})\le \frac{R_T(L;f_{1:T})}{T}.
$$

## Depends on

- [Closed set](../../../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md)
- [Convex set](../../../../../Geometry/convex-geometry/convex-set.md)
- [Closed unit ball of $\mathbb{R}^n$](../../../../../Analysis/function-spaces/radial-sobolev-embedding/closed-unit-ball.md)
- [Blackwell games and approachability of a target](blackwell-game-and-approachability.md)
- [Response-satisfiability and halfspace oracles](response-satisfiability-and-halfspace-oracles.md)
- [Regret for online linear optimization on a compact convex set](online-linear-optimization-regret.md)
- [Negative polar cone](../../../../../Analysis/convex-analysis-and-variations/projections-regularization-and-variational-inequalities/moreau-decomposition/polar-cone.md)

## Proof depends on

- [Distance to a closed convex cone by polar directions](distance-to-a-cone-by-polar-directions.md)

## Sources

- J. Abernethy, P. L. Bartlett and E. Hazan, [*Blackwell Approachability and No-Regret Learning are Equivalent*](https://proceedings.mlr.press/v19/abernethy11b/abernethy11b.pdf), COLT 2011, PMLR 19, §4.2, Algorithm 2 and Theorem 17, equation (9), p. 38.
