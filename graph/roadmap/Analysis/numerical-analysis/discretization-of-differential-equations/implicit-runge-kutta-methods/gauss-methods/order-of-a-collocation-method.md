# A collocation method has the order of its quadrature rule

Let $c_1,\dots,c_s\in[0,1]$ be distinct and let $p\ge1$ be an integer. If the quadrature rule of the [collocation method](collocation-method.md) with these nodes is exact for the polynomials of degree at most $p-1$, that is, if the method satisfies $B(p)$, then the method has [order](order-of-a-runge-kutta-method.md) at least $p$.

## Depends on

- [Collocation method with given nodes](collocation-method.md)
- [Order of a Runge–Kutta method](order-of-a-runge-kutta-method.md)
- [Simplifying conditions B and C](simplifying-conditions-b-and-c.md)

## Proof depends on

- [Stage solutions near the initial state](stage-solutions-near-the-initial-state.md)
- [Collocation polynomial reconstruction and stage correspondence](collocation-polynomial-reconstruction-and-stage-correspondence.md)
- [Collocation polynomials approximate the solution and its derivatives](collocation-polynomials-approximate-the-solution.md)
- [Perturbation formula for a nonlinear differential equation](../../../../ordinary-differential-equations/perturbation-formula-for-a-nonlinear-equation.md): the local error is the integral of the flow derivative applied to the defect of the collocation polynomial, and the defect vanishes at the nodes.
- [Smooth dependence on initial data](../../../../ordinary-differential-equations/dependence-on-initial-data/cont-diff-on-solutions.md): applied to the autonomous system in $(t,y)$, it bounds the derivatives of the integrand.
- [Taylor's theorem with the Lagrange remainder](../../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md): the error of the quadrature rule on an interval of length $h$.

## Expansion

A good expansion:

- checks the statement against the source on collocation methods credited below, with an exact theorem and page;
- gives a page to the bounds, uniform in the step, for the derivatives of the integrand in the perturbation formula;
- gives a page to the error of a quadrature rule of given degree of exactness on an interval of length $h$.

## Sources

The main result is derived here. The following source is credited for the subject only.

- E. Hairer, S. P. Nørsett and G. Wanner, *Solving Ordinary Differential Equations I: Nonstiff Problems*, 2nd edition, Springer, 1993, Section II.7, on the order of collocation methods (not read; unverified).
