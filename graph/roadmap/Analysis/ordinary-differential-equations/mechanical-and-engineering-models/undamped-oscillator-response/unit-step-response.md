# Unit-step response of an undamped oscillator

Let $\omega>0$ be the natural angular frequency. A unit input applied from time zero to an undamped oscillator initially at rest at the origin gives the initial-value problem

$$
x''+\omega^2 x=1,\qquad x(0)=x'(0)=0.
$$

Its displacement at time $t\geq 0$ is

$$
x(t)=\frac{1-\cos(\omega t)}{\omega^2}.
$$

## Depends on

- [Mass–spring–damper as a damped harmonic oscillator](../../../../Physics/classical-mechanics/particles-and-oscillations/forced-damped-oscillator-and-resonance/mass-spring-damper.md)
- [Natural angular frequency of the forced-oscillator convention](../../../../Physics/classical-mechanics/particles-and-oscillations/forced-damped-oscillator-and-resonance/atlas-natural-frequency.md)
- [Initial position and velocity on the one-dimensional line](../../../../Physics/classical-mechanics/particles-and-oscillations/forced-damped-oscillator-and-resonance/initial-conditions.md)

## Proof depends on

- [The transformed equation of an undamped oscillator driven from rest](transformed-equation-of-an-undamped-oscillator.md): with $f = 1$, $M = 1$ and $a = 0$, for the unique solution, the exponential bounds on $x$, $x'$ and $x''$, and the transformed equation at every real $s > 0$
- [Transfer function of an undamped oscillator](transfer-function-of-an-undamped-oscillator.md)
- [Laplace transforms of a constant and of a cosine](laplace-transforms-of-a-constant-and-a-cosine.md)
- [Linearity of the one-sided Laplace transform](linearity-of-the-laplace-transform.md)
- [Uniqueness from a one-sided Laplace transform on a real ray](../../../harmonic-analysis/integral-transforms/uniqueness-of-laplace-and-mellin-transforms/uniqueness-on-a-real-laplace-ray.md)

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), 6th ed., version 6.12 (11 December 2026), dual-licensed CC BY-NC-SA 4.0 and CC BY-SA 4.0, read under CC BY-SA 4.0: §6.2.4, Example 6.2.3, p. 304, for the constant input and its response; §6.1.1, Example 6.1.1, p. 294, and Table 6.1, p. 295, for the transform pairs; §6.1.2, Theorem 6.1.3, and §6.1.3, p. 297, for uniqueness and inversion.
