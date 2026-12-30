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

- [A continuously differentiable map on an open set is locally Lipschitz](../../../Analysis/ordinary-differential-equations/dependence-on-initial-data/locally-lipschitz-on-of-is-open.md): the scalar fields $F(x)=x(1-x^2)$ and $y\mapsto-y$ are polynomials on $\mathbb R$.
- [A locally Lipschitz map on a compact set is Lipschitz there](../../../Chemistry/chemical-kinetics/reaction-diffusion-and-flame-fronts/reaction-diffusion-systems/lipschitz-on-compact-sets.md): this gives a Lipschitz bound for $F$ on each closed interval between $a$ and the proposed limit.
- [Solutions trapped in an interval](../stability-of-equilibria/exists-forall-has-deriv-at-mem-icc.md): the field is nonnegative at the left endpoint and nonpositive at the right endpoint of each such interval.
- [Forward uniqueness](../stability-of-equilibria/eq-on-ici-of-is-integral-curve-on.md): the trapped solution is the horizontal coordinate. For $a\in\{-1,0,1\}$ this coordinate stays at $a$.
- [Monotone convergence from below](../stability-of-equilibria/tendsto-of-forall-mem-ico-pos.md): $F>0$ on $[a,-1)$ for $a<-1$ and on $[a,1)$ for $0<a<1$.
- [Monotone convergence from above](../stability-of-equilibria/tendsto-of-forall-mem-ioc-neg.md): $F<0$ on $(-1,a]$ for $-1<a<0$ and on $(1,a]$ for $a>1$.
- [Scalar exponential solution](../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/invariant-regions/scalar-exp-solution.md): $y(t)=b e^{-t}$ solves the vertical equation with initial value $b$.
- [Decaying exponential tends to zero](../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/tendsto-exp-neg-mul.md): $e^{-t}\to0$.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=241), AMS Graduate Studies in Mathematics 140 (2012), author’s preliminary version, §8.1, pp. 229–230, (8.3), (8.5), and pp. 231, 233, the half-plane basins of the two endpoint equilibria.
