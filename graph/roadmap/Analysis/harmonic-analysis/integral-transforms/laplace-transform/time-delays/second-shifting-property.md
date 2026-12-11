# Time delay in the one-sided Laplace transform

Let $f$ be a real signal on $[0,\infty)$, let $a\ge0$, and delay its start by $a$: set $g(t)=0$ for $0\le t<a$ and $g(t)=f(t-a)$ for $t\ge a$. At a real parameter $s$, suppose the integrals of $e^{-st}f(t)$ on finite intervals $[0,R]$ exist and their limit as $R\to\infty$ is $F(s)$. Then the improper one-sided transform of $g$ converges at the same parameter and

$$\mathcal Lg(s)=e^{-as}F(s).$$

Indeed, for $R>a$, the part before $a$ contributes nothing. Translating $t=a+v$ gives

$$\int_0^R e^{-st}g(t)\,dt=e^{-as}\int_0^{R-a}e^{-sv}f(v)\,dv.$$

The upper limit on the right tends to infinity with $R$.

## Depends on

- [Time shift of a signal](../../../../control-theory/signals-and-linear-systems/shift.md): apply the shift to the signal extended by zero to negative time, not to an arbitrary extension.
- [Unit step path](../../../../../Probability/central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/step-ind.md): the gate includes its starting point, so $g(a)=f(0)$.
- [Oriented interval integral](../../../../../MeasureTheory/integration/oriented-interval-integral.md): here the finite-interval integrals use ordinary length measure and integrable integrands.

## Proof depends on

- [Change of variables on an injective differentiable image](../../../../real-functions/multivariable-calculus/change-of-variables-on-an-injective-differentiable-image.md): translation sends $[0,R-a]$ to $[a,R]$ with derivative one.
- [The exponential product law](../../../../../LinearAlgebra/determinants-and-matrix-identities/commuting-matrix-exponentials/exponential-product-law.md): the scalar identity separates the constant $e^{-as}$ from the translated integrand.

## Related topics

- [Laplace transform with a given value](../has-laplace.md): in the absolutely integrable case this gives the same value; the statement above uses the limit of finite integrals.
- [Time-shift rule for the angular Fourier transform](../../../../control-theory/signals-and-linear-systems/fourier-angular-shift.md): for a whole-line Fourier transform the multiplier is a phase instead.
- [Shifted exponential transform in closed form](../../../../../Biology/epidemiology/behavior-and-control/behavioral-feedback-epidemic-models/shifted-exp-delay-transform-eq.md): the shift multiplier for an exponential density, with a complex parameter.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), sixth edition, version 6.11, §6.2.3, pp. 301–302, especially the second shifting property (6.1) on p. 302. See §6.1.1, pp. 294–295, for the improper integral and the delayed unit step, and §6.2.7, Exercise 6.2.9, p. 306, for deriving (6.1) from that definition.
