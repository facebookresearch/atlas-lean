# Amplitude and phase equations for harmonic heat flow

Let $L>0$ and $\omega>0$ be known. On $[0,L]$ consider $c(x)T_t=(p(x)T_x)_x$ with smooth strictly positive conductivity $p$ and heat capacity $c$, both independent of time and temperature. Drive the left end with $T(t,0)=\cos(\omega t)$ and insulate the right end, $p(L)T_x(t,L)=0$. Measure the amplitude $r(x)=|U(x)|$ of the harmonic response $T(t,x)=\operatorname{Re}(e^{i\omega t}U(x))$ at every position, but not its phase. This is the periodic response, not a temperature snapshot during a transient.

All derivatives at an endpoint are one-sided. The response has a smooth phase $\phi$ with $\phi(0)=0$ and $U=re^{i\phi}$. In these variables the boundary problem is equivalent to

$$(pr')'=pr(\phi')^2,\qquad (pr^2\phi')'=\omega cr^2,\qquad r(0)=1,\quad r'(L)=\phi'(L)=0,$$

with $r>0$.

## Depends on

- [Fick's first law](../../../partial-differential-equations/parabolic-equations/heat-equation/fick-diffusion/fick-flux.md): only for the sign convention of the conductive flux, $-pT_x$ here; the balance used is the variable-coefficient one stated above.
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Nonvanishing of the harmonic temperature response](nonvanishing-of-the-harmonic-temperature-response.md)
- [Product rule for the diffusion term](deriv-mul-deriv.md): splitting the amplitude equation into equations for $r$ and $\phi$.
- Differentiating a primitive of a continuous function (Mathlib, `intervalIntegral.integral_hasDerivAt_right`).
- [Derivative of the complex exponential](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)

## Expansion

Check the heat balance and flux sign against the cited example. Integrate $\operatorname{Im}(U'/U)$ from zero to define $\phi$. Differentiate $Ue^{-i\phi}/r$ to show it is constant. Compare the real and imaginary parts of the equation after multiplication by $e^{-i\phi}$.

## Sources

For the heat equation only: Victor Ivrii, *Partial Differential Equations*, University of Toronto APM346, §1.4.2, Example 1.4.5, (1.4.10)–(1.4.11), pp. 18–19. The result is derived here.

- Mathlib, [derivative of a primitive](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean#L725-L728).
