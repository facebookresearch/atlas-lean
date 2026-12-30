# Response of the unit-frequency oscillator to a rectangular pulse

Let $x$ be the displacement of an undamped oscillator of natural angular frequency $1$, with $x(0)=x'(0)=0$. Apply a unit input from $t=1$ up to, but not including, $t=5$: the equation is $x''+x=\mathbf{1}_{[1,5)}$ for $t\geq 0$, read away from the two switching times with $x$ and $x'$ continuous across each switch. The displacement is

$$
x(t)=\mathbf{1}_{[1,\infty)}(t)\bigl(1-\cos(t-1)\bigr)
    -\mathbf{1}_{[5,\infty)}(t)\bigl(1-\cos(t-5)\bigr),
$$

where $\mathbf{1}_S$ denotes the indicator of $S$.

## Depends on

- [Mass–spring–damper as a damped harmonic oscillator](../../../../Physics/classical-mechanics/particles-and-oscillations/forced-damped-oscillator-and-resonance/mass-spring-damper.md)
- [Natural angular frequency of the forced-oscillator convention](../../../../Physics/classical-mechanics/particles-and-oscillations/forced-damped-oscillator-and-resonance/atlas-natural-frequency.md)
- [Initial position and velocity on the one-dimensional line](../../../../Physics/classical-mechanics/particles-and-oscillations/forced-damped-oscillator-and-resonance/initial-conditions.md)
- [Indicator function of a set](../../../../Algebra/algebraic-identities/indicator-one.md)

## Proof depends on

- [Laplace transform of a derivative](../../../harmonic-analysis/integral-transforms/laplace-transform/laplace-transform-of-a-derivative.md): for $x$, whose derivative is continuous
- [Transfer function of an undamped oscillator](transfer-function-of-an-undamped-oscillator.md)
- [Laplace transform of a delayed unit step](laplace-transform-of-a-delayed-unit-step.md)
- [Linearity of the one-sided Laplace transform](linearity-of-the-laplace-transform.md)
- [Laplace transform of 1 − cos t](laplace-transform-of-one-minus-cosine.md)
- [Time delay in the one-sided Laplace transform](../../../harmonic-analysis/integral-transforms/laplace-transform/time-delays/second-shifting-property.md)
- [Uniqueness from a one-sided Laplace transform on a real ray](../../../harmonic-analysis/integral-transforms/uniqueness-of-laplace-and-mellin-transforms/uniqueness-on-a-real-laplace-ray.md)

## Expansion

Pages needed: the rule $\mathcal{L}\{g'\}(s) = s\,\mathcal{L}\{g\}(s) - g(0)$ for a continuous function $g$ whose derivative is only piecewise continuous, for $g = x'$, since $x''$ jumps at $t = 1$ and $t = 5$; and the exponential order of $x$ and $x'$, so that the transformed equation holds at every large real $s$.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), 6th ed., version 6.12 (11 December 2026), dual-licensed CC BY-NC-SA 4.0 and CC BY-SA 4.0, read under CC BY-SA 4.0: §6.2.3, Example 6.2.2, pp. 302–303, for this response, with the time-shift rule (6.1), p. 302; §6.2.1, Table 6.2 and the paragraph before it, p. 300, for transforms of derivatives of continuous, piecewise smooth functions; §6.1.2, Theorem 6.1.3, p. 297, for uniqueness. The matching of $x$ and $x'$ at the switches is read from the displayed response.
