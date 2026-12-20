# Picard–Lindelöf theorem with an explicit existence interval

Let $U \subseteq \mathbb{R}^{n+1}$ be open, let $f : U \to \mathbb{R}^n$ be continuous, let $(t_0, x_0) \in U$, and write $|\cdot|$ for the Euclidean norm. Suppose that $f$ is locally Lipschitz continuous in its second argument, uniformly with respect to the first: for every compact $V_0 \subseteq U$,

$$\sup_{(t, x) \ne (t, y) \in V_0} \frac{|f(t, x) - f(t, y)|}{|x - y|} < \infty.$$

A solution of the initial value problem $\dot x = f(t, x)$, $x(t_0) = x_0$ on an interval $I \ni t_0$ is a continuously differentiable $x : I \to \mathbb{R}^n$ with $(t, x(t)) \in U$ and $\dot x(t) = f(t, x(t))$ for all $t \in I$ (one-sided derivatives at endpoints of $I$ that belong to $I$) and $x(t_0) = x_0$. Then:

1. There is an interval $I$ containing $t_0$ in its interior on which the initial value problem has a solution $x$, and every solution on $I$ equals $x$.
2. More precisely, let $T, \delta > 0$ with $V = [t_0, t_0 + T] \times \bar B_\delta(x_0) \subseteq U$, where $\bar B_\delta(x_0) = \{x : |x - x_0| \le \delta\}$, let $M$ be the maximum of $|f|$ on $V$, and put $T_0 = \min\{T, \delta / M\}$, with $T_0 = T$ when $M = 0$. Then the initial value problem has a solution on $[t_0, t_0 + T_0]$, and this solution takes its values in $\bar B_\delta(x_0)$. The same holds on $[t_0 - T_0, t_0]$ when $[t_0 - T, t_0] \times \bar B_\delta(x_0) \subseteq U$ and $M$ is the maximum of $|f|$ on that set.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../../../function-spaces/sobolev-embedding-theorem/e.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Topological space](../../../../Topology/topological-spaces/topological-space.md): open sets.
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md)

## Proof depends on

- [Banach's fixed-point theorem: existence](../../../fixed-point-theory/banach-contraction-principle/fixed-point-is-fixed-pt.md): applied to the Picard map on continuous functions with values in $\bar B_\delta(x_0)$ when $T_0 L < 1$, where $L$ is the Lipschitz constant of $f$ on $V$.
- [Banach's fixed-point theorem: uniqueness](../../../fixed-point-theory/banach-contraction-principle/fixed-point-unique.md)
- [Improved Picard–Lindelöf theorem with an integrated existence time](improved-picard-lindelof-theorem.md): removes the restriction $T_0 L < 1$.
- [Extreme value theorem](../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md): the maximum in (2.14).
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md): compactness of the Euclidean cylinder.

## Related topics

- [Picard–Lindelöf theorem with solutions confined to a ball](../../../complex-analysis/geometric-function-theory/loewner-equation/local-existence-and-uniqueness-for-the-chordal-l/picard-exists-ball.md)
- [Cauchy–Peano existence theorem](../cauchy-peano-exists.md): existence without the Lipschitz condition.

## Sources

- G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in Mathematics 140, American Mathematical Society, 2012; author's preliminary version, made available with the publisher's permission, <https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf>, Section 2.2, Theorem 2.2 (Picard–Lindelöf), p. 38 of that copy, with the condition (2.18) on p. 37 and the convention $T_0 = T$ for $M = 0$ stated before it.
