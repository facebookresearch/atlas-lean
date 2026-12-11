# One-sided Laplace transform of a unit-period sawtooth

Let $f(t)=t$ for $0\le t<1$, and repeat these values with period one for all $t\ge0$. For real $s>0$ its Laplace transform is

$$\mathcal Lf(s)=\frac1{s^2}-\frac{e^{-s}}{s(1-e^{-s})}.$$

This is the ramp which resets to zero at each positive integer, not the ramp $t$ on the whole half-line.

## Depends on

- [Piecewise Continuous On Nonneg](../../../../control-theory/optimal-robust-and-adaptive-control/adaptive-control/piecewise-continuous-on-nonneg.md)
- [Laplace transform with a given value](../has-laplace.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/oriented-interval-integral.md)

## Proof depends on

- [One period determines the Laplace transform of a periodic input](one-period-formula.md): put $P=1$; the reset value at the endpoint does not change the integral. Integration by parts gives $\int_0^1 t e^{-st}\,dt=(1-e^{-s})/s^2-e^{-s}/s$.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), sixth edition, version 6.11, §6.2.6, Example 6.2.6, p. 306; the finite-interval integration by parts used there is available in pinned Mathlib as [integration by parts](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/IntegrationByParts.lean#L110 "intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt").
