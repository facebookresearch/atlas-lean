# Convergence of a confined half-orbit to its limit set

Let $n\ge 1$ be an integer, let $M\subseteq\mathbb R^n$ be open and let $f:M\to\mathbb R^n$ be a $C^1$ vector field. For $x\in M$ let $u_x:I_x\to M$ be the maximal solution of $u'_x=f(u_x)$ with $u_x(0)=x$. Fix a direction $\sigma\in\{+,-\}$. The half-orbit $\gamma_\sigma(x)$ consists of the values $u_x(t)$ at times $t\in I_x$ of sign $\sigma$. Its limit set $\omega_\sigma(x)$ consists of the limits in $M$ of $u_x(t_j)$ along sequences $t_j\in I_x$ tending to $\sigma\infty$.

Suppose $\gamma_\sigma(x)$ is contained in a compact set $K\subseteq M$. Then

$$
\lim_{t\to\sigma\infty} d\bigl(u_x(t),\omega_\sigma(x)\bigr)=0.
$$

Here $d(z,S)$ is the infimum of the Euclidean distances from $z$ to points of $S$. The limit concerns distance to the set, not convergence to a specified point of it.

## Depends on

- [Orbits and half-orbits of an autonomous equation](orbits-and-half-orbits.md)
- [Forward limit set of an integral curve](forward-limit-set.md)
- [Backward limit set of an integral curve](backward-limit-set.md)
- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Compact subset](../../../Topology/compactness/compact-subsets/compact-subset.md)
- [The distance to a set is 1-Lipschitz](../../../Topology/metric-spaces/distance-to-a-set.md)

## Proof depends on

- [Compact return criterion for extending an ODE solution](../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/compact-return-criterion-for-extending-an-ode-solution.md)
- [Limits along a time filter](../../topological-symbolic-dynamics/actions-orbits-and-limit-sets/omega-limit-sets/limits-along-a-time-filter.md)
- [Eventual entry into open sets containing the omega-limit](../../topological-symbolic-dynamics/actions-orbits-and-limit-sets/omega-limit-sets/eventual-entry-into-open-sets-containing-the-omega-limit.md)

## Expansion

Remaining results: unboundedness of the maximal time interval in direction $\sigma$ and agreement of the sequential limit set with the time-filter omega-limit on that interval.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), Graduate Studies in Mathematics 140, author’s preliminary version, §6.3, Lemma 6.7, p. 194.
