# Limits from fixed initial points in the cubic flow

For the decoupled cubic flow, the trajectory from a single initial point $(a,b)$ has the forward limit

$$
\lim_{t\to\infty}\Phi(t,(a,b))=
\begin{cases}(-1,0),&a<0,\\(0,0),&a=0,\\(1,0),&a>0.\end{cases}
$$

In particular, for every open ball $B_r(0)$ of positive radius centered at the origin, the union of the individual forward omega-limits is exactly $\{(-1,0),(0,0),(1,0)\}$. Here an individual forward omega-limit is the omega-limit of a singleton along $t\to+\infty$.

## Depends on

- [Decoupled cubic flow in the plane](decoupled-cubic-flow-in-the-plane.md)
- [Limits along a time filter](../../topological-symbolic-dynamics/actions-orbits-and-limit-sets/omega-limit-sets/limits-along-a-time-filter.md)
- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md)

## Proof depends on

- [Monotone convergence from below](../stability-of-equilibria/tendsto-of-forall-mem-ico-pos.md)
- [Monotone convergence from above](../stability-of-equilibria/tendsto-of-forall-mem-ioc-neg.md)
- [Solutions trapped in an interval](../stability-of-equilibria/exists-forall-has-deriv-at-mem-icc.md)
- [Forward uniqueness](../stability-of-equilibria/eq-on-ici-of-is-integral-curve-on.md)
- [Scalar exponential solution](../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/invariant-regions/scalar-exp-solution.md)
- [Decaying exponential tends to zero](../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/tendsto-exp-neg-mul.md): $e^{-t}\to0$.

## Expansion

Attach a scalar sign-and-trapping proof on the intervals separated by $-1,0,1$. This explains the fixed-point limits for (8.3); Teschl states the union in (8.5), pp. 229–230, and gives the endpoint basins on pp. 231 and 233, without this interval-by-interval proof.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=241), AMS Graduate Studies in Mathematics 140 (2012), author’s preliminary version, §8.1, pp. 229–230, (8.3), (8.5), and pp. 231, 233, the half-plane basins of the two endpoint equilibria.
