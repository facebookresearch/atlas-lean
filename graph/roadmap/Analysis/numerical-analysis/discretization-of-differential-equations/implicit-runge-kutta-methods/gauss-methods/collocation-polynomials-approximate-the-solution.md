# Collocation polynomials approximate the solution and its derivatives

Let $c_1,\dots,c_s\in[0,1]$ be distinct, let $f:\mathbb R\times\mathbb R^d\to\mathbb R^d$ be infinitely differentiable, and let $y$ be a solution of $y'=f(t,y)$ on $[t_0,t_0+H]$ with $y(t_0)=y_0$, where $H>0$. There are $h_0\in(0,H]$ and $C\ge0$ and, for every $h\in(0,h_0)$, a [collocation polynomial](polynomial-collocation-at-distinct-runge-kutta-nodes.md) $u_h$ for the step $h$ such that $u_h(t_0+c_ih)\to y_0$ as $h\to0$ for every $i$ and

$$
\max_{t_0\le t\le t_0+h}\bigl|u_h^{(k)}(t)-y^{(k)}(t)\bigr|\le C\,h^{s+1-k}\qquad(k=0,1,\dots,s).
$$

In particular every derivative of $u_h$ is bounded on $[t_0,t_0+h]$ uniformly in $h$.

## Depends on

- [Polynomial collocation at distinct Runge–Kutta nodes](polynomial-collocation-at-distinct-runge-kutta-nodes.md)

## Proof depends on

- [Collocation polynomial reconstruction and stage correspondence](collocation-polynomial-reconstruction-and-stage-correspondence.md)
- [Stage solutions near the initial state](stage-solutions-near-the-initial-state.md)
- [The conditions B(s) and C(s) determine a method with distinct nodes](collocation-methods-and-the-simplifying-conditions.md): the coefficients of the method are integrals of the Lagrange basis polynomials.
- [Lagrange interpolant](../../../../approximation-theory/polynomial-approximation-and-interpolation/lagrange-interpolation/eval-interpolant.md) and [Polynomial equality from agreement at distinct nodes](../../../../approximation-theory/polynomial-approximation-and-interpolation/lagrange-interpolation/rational-interpolation-at-distinct-nodes-by-subr/polynomial-equality-at-distinct-nodes.md): interpolation at the nodes reproduces the Taylor polynomial of $y'$ of degree at most $s-1$.
- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): bounds $u_h-y$ by its derivative.
- [Derivative of an interval integral at the upper endpoint](../../../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md): the derivative of the collocation polynomial, which is an integral of the Lagrange basis polynomials.
- [Mean-value bound for a continuously differentiable Banach-valued path](../../../../calculus-in-normed-spaces/frechet-derivatives/directional-derivatives-on-banach-spaces/mean-value-bound-for-a-continuously-differentiable-path.md): for a Lipschitz constant of $f$ in the state on $[t_0,t_0+H]$ times a closed ball.
- [Taylor's theorem with the Lagrange remainder](../../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md): bounds the error of interpolating $y'$ at the nodes, together with the derivatives of that error.
- [Solutions of initial value problems with a $C^k$ right-hand side are $C^{k+1}$](../../../../ordinary-differential-equations/existence-and-uniqueness-of-solutions/picard-iteration/solutions-of-c-k-equations-are-c-k-plus-one.md): the solution $y$ is infinitely differentiable.

## Expansion

A good expansion:

- checks the statement against the source on collocation methods credited below, with an exact theorem and page;
- gives a page to the bound for the interpolation error of $y'$ at the nodes and for its derivatives, uniform in the step;
- gives a page to the bound for $u_h-y$ at the nodes, which absorbs the Lipschitz term for small steps.

## Sources

The main result is derived here. The following source is credited for the subject only.

- E. Hairer, S. P. Nørsett and G. Wanner, *Solving Ordinary Differential Equations I: Nonstiff Problems*, 2nd edition, Springer, 1993, Section II.7, on the derivatives of the collocation polynomial (not read; unverified).
