# Displacement of an undamped oscillator from rest

Let $\omega_0>0$ and let the real input $f$ be continuous on $[0,\infty)$ and zero at negative times. Consider the initial value problem

$$
x''(t)+\omega_0^2x(t)=f(t)\quad(t>0),\qquad x(0)=x'(0^+)=0.
$$

For $t\ge 0$ the displacement is

$$
x(t)=\int_0^t f(\tau)\,\frac{\sin(\omega_0(t-\tau))}{\omega_0}\,d\tau.
$$

## Idea

An input applied at time $\tau$ has acted for $t-\tau$ units of time when the position is observed. The sine kernel evaluates the impulse response at this delay. Its value at delay zero vanishes, so the first derivative starts at zero. Its right derivative there is one, so the second derivative picks up the current input.

## Depends on

- [Natural angular frequency of the forced-oscillator convention](../../../../Physics/classical-mechanics/particles-and-oscillations/forced-damped-oscillator-and-resonance/atlas-natural-frequency.md) fixes the restoring coefficient.
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md) applies to $f$ on the nonnegative half-line.
- [Derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md) applies to the positive-time equation. The initial velocity is taken from the right.
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md) runs over input times from zero to the observation time.

## Proof depends on

- [Unit-impulse response of an undamped oscillator](impulse-response-of-the-undamped-oscillator.md) gives the sine kernel.
- [Second derivative of the oscillator convolution](second-derivative-of-the-oscillator-convolution.md) transfers the two derivatives to the causal kernel.
- [Causal convolution with a unit impulse](causal-convolution-with-a-unit-impulse.md) recovers the input $f(t)$ when the restoring term cancels the regular part of the second derivative.

## Related topics

- [Duhamel's formula](../../../ordinary-differential-equations/duhamel-variation-of-constants.md) describes the corresponding construction for a first-order equation using an operator exponential.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), 6th ed., version 6.12 (11 December 2026), §6.3.1, (6.2), p. 308, for causal convolution, and Example 6.3.4, pp. 309–310, for the displacement formula. The argument after Example 6.4.2 in §6.4.3, p. 316, works directly with the impulse response.
