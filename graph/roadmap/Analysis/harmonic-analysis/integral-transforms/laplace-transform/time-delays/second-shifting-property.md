# Time delay in the one-sided Laplace transform

Let $f$ be a real, piecewise continuous signal on $[0,\infty)$ of exponential order $c$, let $s>c$ be real, and set $F(s)=\mathcal Lf(s)$. For a delay $a\ge0$, set $g(t)=0$ for $0\le t<a$ and $g(t)=f(t-a)$ for $t\ge a$. Then the one-sided Laplace transform of $g$ exists at $s$ and

$$\mathcal Lg(s)=e^{-as}F(s).$$

## Depends on

- [Time shift of a signal](../../../../control-theory/signals-and-linear-systems/shift.md): apply the shift to the signal extended by zero to negative time, not to an arbitrary extension.
- [Unit step path](../../../../../Probability/central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/step-ind.md): the gate includes its starting point, so $g(a)=f(0)$.
- [Oriented interval integral](../../../../../MeasureTheory/integration/oriented-interval-integral.md): here the finite-interval integrals use ordinary length measure and integrable integrands.

## Proof depends on

- [Change of variables on an injective differentiable image](../../../../real-functions/multivariable-calculus/change-of-variables-on-an-injective-differentiable-image.md): translation sends $[0,R-a]$ to $[a,R]$ with derivative one.
- [The exponential product law](../../../../../LinearAlgebra/determinants-and-matrix-identities/commuting-matrix-exponentials/exponential-product-law.md): the scalar identity separates the constant $e^{-as}$ from the translated integrand.

## Related topics

- [Laplace transform with a given value](../has-laplace.md): Here the weighted signals are absolutely integrable, so the integral agrees with the one-sided transform above.
- [Time-shift rule for the angular Fourier transform](../../../../control-theory/signals-and-linear-systems/fourier-angular-shift.md): for a whole-line Fourier transform the multiplier is a phase instead.
- [Shifted exponential transform in closed form](../../../../../Biology/epidemiology/behavior-and-control/behavioral-feedback-epidemic-models/shifted-exp-delay-transform-eq.md): the shift multiplier for an exponential density, with a complex parameter.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), 6th ed., v6.11, §6.2.3, (6.1), p. 302, states the second shifting property. Its derivation from the integral definition is posed as an exercise in §6.2.7, Exercise 6.2.9, p. 306. For the integral and the sufficient convergence hypotheses used here see §§6.1.1–2, pp. 294–297.
