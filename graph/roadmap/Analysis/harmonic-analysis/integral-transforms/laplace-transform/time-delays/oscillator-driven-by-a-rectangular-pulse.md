# Laplace transform of the rectangular-pulse oscillator displacement

Write $H_a(t)=1$ for $t\ge a$ and $H_a(t)=0$ for $t<a$. Consider a unit-frequency oscillator initially at rest, with forcing equal to one on $[1,5)$ and zero otherwise:

$$x''+x=H_1-H_5,\qquad x(0)=x'(0)=0.$$

For real $s>0$ its displacement transform is

$$X(s)=\frac{e^{-s}-e^{-5s}}{s(s^2+1)}.$$

Here the equation is read on the three open time intervals separated by $t=1$ and $t=5$, with $x$ and $x'$ continuous across the two switches.

## Depends on

- [Unit step path](../../../../../Probability/central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/step-ind.md)
- [Laplace transform with a given value](../has-laplace.md): $X(s)$ is the convergent transform of $x$.
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): primes here denote ordinary time derivatives, from the right at the initial time.

## Proof depends on

- [Response of the unit-frequency oscillator to a rectangular pulse](../../../../ordinary-differential-equations/mechanical-and-engineering-models/undamped-oscillator-response/rectangular-pulse-response.md)
- [Laplace transform of a derivative](../laplace-transform-of-a-derivative.md): the first differentiation uses the initial displacement; a second differentiation on the smooth pieces uses the initial velocity and the matching velocities at the switches.
- [Time delay in the one-sided Laplace transform](second-shifting-property.md): delaying the constant unit input by one and five gives the two exponential factors in the forcing transform.

## Expansion

Attach the transform of the constant unit signal, forward linearity, and the piecewise second-derivative rule used in Lebl’s Example 6.2.2, pp. 302–303 (Example 6.1.4 and Theorem 6.1.1, pp. 294–295; §6.2.1, Table 6.2, p. 300). Attach the rectangular-pulse response for the solution and its time bound.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), sixth edition, version 6.11, §6.2.3, Example 6.2.2, pp. 302–303, and (6.1), p. 302; §6.2.1, Table 6.2, p. 300, for derivative transforms; §6.1.1, Example 6.1.4 and Theorem 6.1.1, pp. 294–295, for the delayed step and linearity.
