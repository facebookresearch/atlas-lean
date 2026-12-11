# Displacement of an oscillator driven by a rectangular pulse

Write $H_a(t)=1$ for $t\ge a$ and $H_a(t)=0$ for $t<a$. Consider a unit-frequency oscillator initially at rest, with forcing equal to one on $[1,5)$ and zero otherwise:

$$x''+x=H_1-H_5,\qquad x(0)=x'(0)=0.$$

For real $s>0$ its displacement transform is

$$X(s)=\frac{e^{-s}-e^{-5s}}{s(s^2+1)}.$$

In time, the displacement is the difference of two delayed step responses:

$$x(t)=H_1(t)\bigl(1-\cos(t-1)\bigr)-H_5(t)\bigl(1-\cos(t-5)\bigr),\qquad t\ge0.$$

The equation holds for $0<t<1$, $1<t<5$ and $t>5$. Displacement and velocity match across each switch; no value of the classical second derivative is required at $t=1$ or $t=5$.

## Depends on

- [Unit step path](../../../../../Probability/central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/step-ind.md)
- [Laplace transform with a given value](../has-laplace.md): $X(s)$ is the convergent transform of $x$.
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): primes here denote ordinary time derivatives, from the right at the initial time.

## Proof depends on

- [Laplace transform of a derivative](../laplace-transform-of-a-derivative.md): the first differentiation uses the initial displacement; a second differentiation on the smooth pieces uses the initial velocity and the matching velocities at the switches.
- [Time delay in the one-sided Laplace transform](second-shifting-property.md): the factors $e^{-s}$ and $e^{-5s}$ delay the response $1-\cos t$ by one and five units respectively.

## Expansion

Supply the piecewise second-derivative transform used in §6.2.1, Table 6.2, and the inversion of the step response used in §6.2.3, Example 6.2.2, from Table 6.1 and one-sided uniqueness.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), sixth edition, version 6.11, §6.2.3, Example 6.2.2, pp. 302–303, and (6.1), p. 302; §6.2.1, Table 6.2, p. 300, for derivative transforms; §6.1.1, Table 6.1 and Theorem 6.1.1, p. 295, and §6.1.2, Theorem 6.1.3, p. 297, for the transform pair and inversion.
