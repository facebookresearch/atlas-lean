# Laplace transform of the rectangular-pulse oscillator displacement

Let $H_a(t)$ equal $0$ for $t<a$ and $1$ for $t\ge a$. A unit force acts from time $1$ until time $5$. Let $x:[0,\infty)\to\mathbb R$ be the displacement of an undamped oscillator of unit angular frequency initially at rest, so that

$$
x''(t)+x(t)=H_1(t)-H_5(t),\qquad x(0)=x'(0)=0.
$$

The equation holds on $(0,1)$, $(1,5)$ and $(5,\infty)$. The displacement and velocity are continuous on $[0,\infty)$, with a right derivative at zero. For every real $s>0$ the one-sided Laplace transform of the displacement converges and is given by

$$
X(s)=\int_0^\infty e^{-st}x(t)\,dt
=\frac{e^{-s}-e^{-5s}}{s(s^2+1)}.
$$

## Idea

The first step turns the force on. Subtracting the second step turns it off. Each is a delayed copy of the constant unit signal, so the input transform is $(e^{-s}-e^{-5s})/s$. The acceleration jumps at both switches, but the matching velocities cancel the internal boundary terms. Starting from rest removes the two initial terms, leaving

$$
(s^2+1)X(s)=\frac{e^{-s}-e^{-5s}}{s}.
$$

## Depends on

- [Indicator function of a set](../../../../../Algebra/algebraic-identities/indicator-one.md). $H_a$ is the indicator of $[a,\infty)$.
- [A derivative vector at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivatives-of-functions-of-one-variable/a-derivative-vector-at-a-point.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Laplace transform with a given value](../has-laplace.md)

## Proof depends on

- [Response of the unit-frequency oscillator to a rectangular pulse](../../../../ordinary-differential-equations/mechanical-and-engineering-models/undamped-oscillator-response/rectangular-pulse-response.md). The shifted cosine terms and their first derivatives are bounded. The equation then bounds the acceleration on each open piece.
- [Laplace transform of the constant unit signal](../has-laplace-one.md)
- [Time delay in the one-sided Laplace transform](second-shifting-property.md). The delays are $1$ and $5$.
- [Laplace transform of a difference](../has-laplace-sub.md). Subtract the two delayed inputs.
- [Laplace transform of a piecewise continuous second derivative](piecewise-second-derivative.md). The equation fixes the one-sided acceleration limits. Values at the two switches do not affect the integral.
- [Laplace transform of a sum](../has-laplace-add.md). Combine the acceleration and displacement terms.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), 6th ed., version 6.12 (11 December 2026), §6.2.3, (6.1) and Example 6.2.2, pp. 302–303, for the two shifts and the oscillator. See §6.1.1, Examples 6.1.1 and 6.1.4 and Theorem 6.1.1, pp. 294–295, for the unit signal, delayed step and linearity, and §6.2.1, Table 6.2, p. 300, for the derivative rule.
