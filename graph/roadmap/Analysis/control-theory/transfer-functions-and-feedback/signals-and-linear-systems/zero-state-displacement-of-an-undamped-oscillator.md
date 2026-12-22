# Zero-state displacement from the oscillator impulse response

Let $\omega_0>0$ and let $f$ be a real, continuous input on $[0,\infty)$, extended by zero to negative times. For the undamped oscillator

$$x''(t)+\omega_0^2 x(t)=f(t)\quad(t>0),\qquad x(0)=x'(0^+)=0,$$

the displacement at $t\ge0$ is the convolution of the input with the causal impulse response:

$$x(t)=\int_0^t f(\tau)\,\frac{\sin\bigl(\omega_0(t-\tau)\bigr)}{\omega_0}\,d\tau.$$

## Depends on

- [Causal impulse response of a scalar differential equation](causal-impulse-response-of-a-scalar-equation.md)
- [Natural angular frequency of the forced-oscillator convention](../../../../Physics/classical-mechanics/particles-and-oscillations/forced-damped-oscillator-and-resonance/atlas-natural-frequency.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md): the convolution at $t$ uses input times from $0$ to $t$.

## Proof depends on

- [Unit-impulse response of an undamped oscillator](impulse-response-of-the-undamped-oscillator.md): its sine kernel is convolved with the input.

## Expansion

Attach the causal convolution identities $D^2(f*h)=f*D^2h$ and $f*\delta_0=f$ used in Lebl, §6.4.2–3, pp. 314–316, where the second derivative of the zero-extended kernel includes an impulse.

## Related topics

- [Duhamel's formula (variation of constants)](../../../ordinary-differential-equations/duhamel-variation-of-constants.md): the first-order version uses an operator exponential in the integral rather than the scalar sine kernel.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §6.3.1, equation (6.2), p. 308 (convolution), §6.3, Example 6.3.4, pp. 309–310 (displacement formula), and §6.4.2–3, pp. 314–316 (impulse identity and convolution argument after Example 6.4.2).
