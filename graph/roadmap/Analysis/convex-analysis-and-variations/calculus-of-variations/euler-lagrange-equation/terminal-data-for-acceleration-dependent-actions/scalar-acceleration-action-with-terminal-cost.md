# Scalar acceleration action with terminal cost

Let $t_0<t_1$ be fixed times and let $q$ be a smooth real curve on $[t_0,t_1]$. An acceleration-dependent action with a terminal cost is

$$S[q]=\int_{t_0}^{t_1} L(q(t),q'(t),q''(t),t)\,dt+M(q(t_1),q'(t_1)),$$

where $L(z,v,a,t)$ and $M(z,v)$ are smooth real functions. The first three arguments of $L$ record position, velocity and acceleration. The endpoint derivatives are taken from within the time interval.

## Depends on

- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=315), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §10.2.5, (10.2.16), p. 305, and the terminal term specified after (10.2.18), p. 306; smoothness convention, Assumption 10.1.1, p. 297.
