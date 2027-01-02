# Boundary rest points decide the average increase along boundary orbits

Let $n \ge 2$, let $A$ be a real $n \times n$ matrix and $S_n = \{x \in \mathbb R^n : x_i \ge 0, \ \sum_i x_i = 1\}$. Consider the [replicator equation](is-solution.md) $\dot x_i = x_i((Ax)_i - x \cdot Ax)$ on $S_n$. Let $p$ be a point in the interior of $S_n$ and $\Psi(x) = p \cdot Ax - x \cdot Ax$.

1. For a nonempty set $I \subset \{1, \dots, n\}$ let

    $$
    C_I = \{x \in S_n : x_i = 0 \text{ for } i \notin I, \ (Ax)_i = (Ax)_j \text{ for } i, j \in I\} .
    $$

    This is a convex polytope or empty. The set of the [rest points](is-rest-point.md) on the boundary of $S_n$ is the union of the $C_I$ with $I \ne \{1, \dots, n\}$, and $\Psi$ is affine on each $C_I$. So $\Psi(b) > 0$ for all boundary rest points $b$ if and only if this holds for the finitely many vertices of these $C_I$.
2. If $\Psi(b) > 0$ for all rest points $b$ on the boundary of $S_n$, then for every solution $x(t)$ in the boundary of $S_n$ there is a $T > 0$ with

    $$
    \int_0^T \Psi(x(t)) \, dt > 0 .
    $$

## Depends on

- [Solution of the replicator equation](is-solution.md)
- [Rest point of the replicator equation](is-rest-point.md)

## Proof depends on

- [Rest points equalize fitness on their support](is-rest-point-iff-eq-mean-fitness-on-sup.md)
- [Invariance of the faces of the simplex](eq-zero-of-eq-zero.md)
- [Present strategies stay present](pos-of-pos.md)
- [Invariance of the simplex (Hofbauer–Sigmund 1998, §7.1)](mem-simplex.md)
- [Uniqueness of replicator solutions](eq-of-initial.md)
- [Continuous dependence on initial data for a `C¹` field](../../../Analysis/ordinary-differential-equations/dependence-on-initial-data/continuous-on-solutions-of-cont-diff-on.md), for the flow on the simplex
- [Compact return criterion for extending an ODE solution](../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/compact-return-criterion-for-extending-an-ode-solution.md), for solutions in the simplex at all times
- [Invariant measures on the `ω`-limit set of a trajectory](../../../Dynamics/ergodic-theory/invariant-laws-and-extensions/exists-mem-invariant-probability-measure-2.md), applied to an orbit without such a $T$
- [Integrable coboundaries have integral zero](../../../Dynamics/ergodic-theory/invariant-laws-and-extensions/integral-coboundary-eq-zero.md), applied to $\log x_i$

## Expansion

A good expansion shows that the mean of an invariant probability measure on the interior of a face is a rest point in this face, at which $\Psi$ has the value of its integral.

## Related topics

- [Zero growth rate in the ecological equations of a species present almost everywhere](../evolutionary-games-graphs-and-within-host-models/evolutionary-dynamics-and-games/growth-rate-eq-zero-of-ae-density-pos.md): the same use of invariant measures for ecological equations

## Sources

- J. Hofbauer and K. Sigmund, Evolutionary game dynamics, Bull. Amer. Math. Soc. 40 (2003), 479–519, <https://doi.org/10.1090/S0273-0979-03-00988-1>, Theorem 5 (not read; unverified), for the condition on the boundary rest points.

The statements given here and their proofs are derived here.
