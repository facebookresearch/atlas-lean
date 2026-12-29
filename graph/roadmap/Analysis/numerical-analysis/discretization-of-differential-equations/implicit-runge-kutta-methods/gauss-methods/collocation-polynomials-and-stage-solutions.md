# Collocation polynomials correspond to stage solutions

Let $c_1,\dots,c_s\in[0,1]$ be distinct, let $f:\mathbb R\times\mathbb R^d\to\mathbb R^d$ be a function, $(t_0,y_0)\in\mathbb R\times\mathbb R^d$ and $h\ne0$. A *collocation polynomial* for these data is a polynomial map $u:\mathbb R\to\mathbb R^d$ of degree at most $s$ with

$$
u(t_0)=y_0,\qquad u'(t_0+c_ih)=f\bigl(t_0+c_ih,\,u(t_0+c_ih)\bigr)\quad(i=1,\dots,s).
$$

The map $u\mapsto\bigl(u(t_0+c_1h),\dots,u(t_0+c_sh)\bigr)$ is a bijection from the collocation polynomials onto the solutions of the stage equations of the [collocation method](collocation-method.md) with the nodes $c_1,\dots,c_s$, and the step that belongs to such a solution is $u(t_0+h)$.

## Depends on

- [Collocation method with given nodes](collocation-method.md)
- [Runge–Kutta method with a general Butcher tableau](../runge-kutta-method.md)

## Proof depends on

- [The conditions B(s) and C(s) determine a method with distinct nodes](collocation-methods-and-the-simplifying-conditions.md): the coefficients of the method are integrals of the Lagrange basis polynomials.
- [Lagrange interpolant](../../../../approximation-theory/polynomial-approximation-and-interpolation/lagrange-interpolation/eval-interpolant.md) and [Polynomial equality from agreement at distinct nodes](../../../../approximation-theory/polynomial-approximation-and-interpolation/lagrange-interpolation/rational-interpolation-at-distinct-nodes-by-subr/polynomial-equality-at-distinct-nodes.md), for each coordinate: $u'$ has degree at most $s-1$, so it is the interpolant of its values at the $s$ nodes.
- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): recovers $u$ from $u'$, in the variable $\tau$ with $t=t_0+\tau h$, so also for $h<0$.
- [Derivative of an interval integral at the upper endpoint](../../../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md): differentiates the polynomial that is built from a stage solution as an integral.

## Expansion

A good expansion:

- checks the statement against the source on collocation methods credited below, with an exact theorem and page;
- gives a page to the formula for a collocation polynomial in terms of its slopes at the nodes, from which both directions follow.

## Sources

The main result is derived here. The following source is credited for the notion of a collocation polynomial.

- E. Hairer, S. P. Nørsett and G. Wanner, *Solving Ordinary Differential Equations I: Nonstiff Problems*, 2nd edition, Springer, 1993, Section II.7, on the equivalence of collocation methods with implicit Runge–Kutta methods (not read; unverified).
