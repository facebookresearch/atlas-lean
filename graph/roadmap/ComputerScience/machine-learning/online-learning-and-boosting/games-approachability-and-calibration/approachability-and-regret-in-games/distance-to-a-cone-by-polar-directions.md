# Distance to a closed convex cone by polar directions

Let $C\subseteq\mathbb R^d$ be a nonempty closed convex cone, closed under
addition and nonnegative scaling. Write $C^\circ$ for its negative polar,
so $\langle\theta,c\rangle\le 0$ for all $c\in C$ when $\theta\in C^\circ$.
For every $z\in\mathbb R^d$ the Euclidean distance satisfies

$$
\operatorname{dist}(z,C)=
\max_{\theta\in C^\circ,\ \|\theta\|_2\le 1}\langle\theta,z\rangle.
$$

## Depends on

- [Closed set](../../../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md)
- [Convex set](../../../../../Geometry/convex-geometry/convex-set.md)
- [Closed unit ball of $\mathbb{R}^n$](../../../../../Analysis/function-spaces/radial-sobolev-embedding/closed-unit-ball.md)
- [Negative polar cone](../../../../../Analysis/convex-analysis-and-variations/projections-regularization-and-variational-inequalities/moreau-decomposition/polar-cone.md)
- [The distance to a set is 1-Lipschitz](../../../../../Topology/metric-spaces/distance-to-a-set.md)

## Proof depends on

- [The convex projection minimizes the distance to the set](../../../../../Analysis/hilbert-spaces/hilbert-projection-theorem/convex-projection-norm-eq-i-inf.md)
- [Cone projection residual lies in the negative polar](../../../../../Analysis/convex-analysis-and-variations/projections-regularization-and-variational-inequalities/moreau-decomposition/sub-convex-projection-mem-polar-cone.md)
- [Cone projection residual is orthogonal to the projection](../../../../../Analysis/convex-analysis-and-variations/projections-regularization-and-variational-inequalities/moreau-decomposition/convex-projection-inner-self.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Sources

- J. Abernethy, P. L. Bartlett and E. Hazan, [*Blackwell Approachability and No-Regret Learning are Equivalent*](https://proceedings.mlr.press/v19/abernethy11b/abernethy11b.pdf), COLT 2011, PMLR 19, §4.1, Definition 11, p. 34, and Lemma 13, equations (3) to (6), p. 35, in the closed case used by the projection proof.
