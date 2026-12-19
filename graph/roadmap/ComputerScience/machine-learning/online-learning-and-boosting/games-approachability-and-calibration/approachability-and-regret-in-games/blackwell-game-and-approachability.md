# Blackwell games and approachability of a target

A Blackwell game has nonempty compact convex action sets $X\subseteq\mathbb R^n$
and $Y\subseteq\mathbb R^m$. Its payoff $u:X\times Y\to\mathbb R^d$ is biaffine:
it preserves convex combinations in each variable with the other held fixed.
The players know the nonempty closed convex target $S\subseteq\mathbb R^d$.

A strategy $A$ chooses $x_t=A(y_1,\ldots,y_{t-1})\in X$ before seeing
$y_t\in Y$, starting with the empty history. Its approachability distance for
$T\ge 1$ and the sequence $y_{1:T}=(y_1,\ldots,y_T)$ is

$$
D_T(A;y_{1:T})=\operatorname{dist}\left(\frac1T\sum_{t=1}^T u(x_t,y_t),S\right),
\qquad \operatorname{dist}(z,S)=\inf_{s\in S}\|z-s\|_2.
$$

The target is **approachable** if there is one such strategy for which
$D_T(A;y_{1:T})\to 0$ along every infinite sequence of opposing actions.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../../../Analysis/function-spaces/radial-sobolev-embedding/rn.md)
- [Compact subset](../../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Closed set](../../../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md)
- [Convex set](../../../../../Geometry/convex-geometry/convex-set.md)
- [Running average of a sequence](../../../../../GameTheory/noncooperative-games/blackwell-approachability/average.md)
- [The distance to a set is 1-Lipschitz](../../../../../Topology/metric-spaces/distance-to-a-set.md)

## Proof depends on

None.

## Sources

- J. Abernethy, P. L. Bartlett and E. Hazan, [*Blackwell Approachability and No-Regret Learning are Equivalent*](https://proceedings.mlr.press/v19/abernethy11b/abernethy11b.pdf), COLT 2011, PMLR 19, §§2.1 to 2.3, pp. 29-31, Definitions 4 and 5; §4.2, pp. 36-37, for the finite-horizon distance.
