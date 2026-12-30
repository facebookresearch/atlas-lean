# Similarity reduction with the singular flux constant

Let $u:(0,\infty)\times(0,\infty)\to\mathbb R$ be smooth and suppose that
$u(x,t)=h\,u(hx,ht)$ for all $x,t,h>0$. Set $F(z)=u(z,1)$ for $z>0$. Then

$$
u(x,t)=\frac{1}{t}F\!\left(\frac{x}{t}\right).
$$

With $u_t$ taken at fixed $x$ and $u_x$ at fixed $t$, the equation

$$
u_t=(xu_x)_x\qquad (x,t>0)
$$

holds if and only if there is a single constant $C\in\mathbb R$ such that

$$
z\bigl(F'(z)+F(z)\bigr)=C\qquad (z>0).
$$

Equivalently, for that same constant,

$$
e^z F(z)=e F(1)+C\int_1^z\frac{e^w}{w}\,dw\qquad (z>0).
$$

The integral is oriented: for $0 < z < 1$ it is the negative of the integral from $z$ to $1$.
No condition at $x=0$ is imposed here, and $C$ need not be zero.

## Depends on

- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md) of every finite order on the open quadrant
- [Classical time derivative](../../../../function-spaces/sobolev-classes-on-space-time-cylinders/time-deriv.md) and [derivative in one variable](../../../../calculus-in-normed-spaces/frechet-derivatives/derivatives-of-functions-of-one-variable/a-derivative-vector-at-a-point.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md) with Lebesgue measure

## Proof depends on

- [Chain rule in one variable](../../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md) over the reals and [product rule for partial derivatives](../../../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md)
- [Mean value theorem for real functions](../../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md) for constancy on the positive ray
- [Derivative of the real exponential](../../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/green-functions-for-dirichlet-problems/real-exponential-derivative.md)
- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md) and [derivative of an interval integral at the upper endpoint](../../../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md)

## Sources

The reduction and the formula with an arbitrary flux constant are derived here.

- For the equation and the similarity setting only: Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=135), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026), Chapter 3, Problem 13, printed p. 125 (not read; unverified).
