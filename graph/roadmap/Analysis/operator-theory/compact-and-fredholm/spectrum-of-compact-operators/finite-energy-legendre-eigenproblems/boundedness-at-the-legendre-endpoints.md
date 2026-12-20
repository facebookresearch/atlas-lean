# Boundedness at the Legendre endpoints

Let $u:(-1,1)\to\mathbb C$ be a nonzero twice continuously differentiable function. For some $\lambda\in\mathbb C$, suppose

$$
-((1-x^2)u'(x))'=\lambda u(x),\qquad
\int_{-1}^1\bigl((1-x^2)|u'(x)|^2+|u(x)|^2\bigr)\,dx<\infty.
$$

Then $u$ is bounded near each of $-1$ and $1$ inside the interval. No boundary values are assumed.

## Depends on

- [Finite-energy Legendre problem](finite-energy-legendre-problem.md): the order-zero equation and the weighted energy condition.
- Boundedness near an endpoint means that the modulus has a finite upper bound on some one-sided neighborhood inside the interval.

## Proof depends on

- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): differences of the flux $(1-x^2)u'$ and of $u$ on compact subintervals.
- [Hölder's inequality for functions with values in $[0, \infty]$](../../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md): the exponent pair $(2,2)$ for the integral of $|u|$ on a short interval.
- [Integral affine reciprocal](../../../../real-functions/integration/evaluations-of-definite-and-improper-integrals/definite-integrals-of-elementary-functions/integral-affine-reciprocal.md): logarithmic divergence of the integral of the reciprocal distance to an endpoint.
- [Derivatives and integrals of power laws](../../../../real-functions/integration/elementary-derivatives-and-integrals/has-deriv-at-and-integral-power-law.md): integrability of the inverse square root of that distance.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, §10.5, Example 10.32, p. 272](https://www.math.ucdavis.edu/~hunter/book/ch10.pdf#page=29), World Scientific (2001), (10.39) and the paragraph following it, for exclusion of unbounded solutions at the two singular endpoints (not read; unverified).
