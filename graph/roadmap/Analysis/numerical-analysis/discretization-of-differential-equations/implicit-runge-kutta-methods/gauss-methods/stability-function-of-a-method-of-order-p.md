# The stability function of a method of order p approximates the exponential

Let an $s$-stage [Runge–Kutta method](../runge-kutta-method.md) have [order](order-of-a-runge-kutta-method.md) at least $p$ and let $R$ be its [stability function](../stability-function-of-a-runge-kutta-method.md). Then

$$
R(z)-e^z=O(z^{p+1})\qquad(z\to0,\ z\in\mathbb C).
$$

## Depends on

- [Order of a Runge–Kutta method](order-of-a-runge-kutta-method.md)
- [Runge–Kutta steps on the test equation multiply by a rational stability function](../stability-function-of-a-runge-kutta-method.md)

## Proof depends on

None.

## Expansion

A good expansion:

- checks the statement against the source on stability functions credited below, with an exact theorem and page;
- gives a page to the step from an estimate for positive real $h$ to one for complex $z$, for functions that are analytic at $0$.

## Sources

The main result is derived here. The stability function is that of the [page linked above](../stability-function-of-a-runge-kutta-method.md), and the following source is credited for the subject only.

- E. Hairer and G. Wanner, *Solving Ordinary Differential Equations II: Stiff and Differential-Algebraic Problems*, 2nd edition, Springer, 1996, Section IV.3, on the stability function of implicit Runge–Kutta methods (not read; unverified).
