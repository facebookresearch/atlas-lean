# First three moments of the complementary error function

For $j=0,1,2$ the function $s\mapsto s^j\operatorname{erfc}(s)$ is integrable on $(0,\infty)$, and

$$
\int_0^\infty\operatorname{erfc}(s)\,ds=\frac1{\sqrt\pi},\qquad
\int_0^\infty s\operatorname{erfc}(s)\,ds=\frac14,\qquad
\int_0^\infty s^2\operatorname{erfc}(s)\,ds=\frac1{3\sqrt\pi}.
$$

## Depends on

- [Complementary error function](erfc.md): the complementary error function.

## Proof depends on

- [Tail integral form of the complementary error function](erfc-tail.md): $\operatorname{{erfc}}$ as a tail integral of $e^{{-v^2}}$.
- [The complementary error function is nonnegative on [0, ∞)](erfc-nonneg.md): $\operatorname{{erfc}}\ge0$ on $[0,\infty)$.
- Tonelli's theorem for the product of Lebesgue measures, product to iterated integral (Mathlib, `MeasureTheory.lintegral_prod`).
- [Tonelli's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md): exchanging the order of the two nonnegative integrals.
- [Integral of a nonnegative integrable function](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/of-real-integral-eq-lintegral-of-real.md): real integrals of nonnegative integrable functions as extended integrals.
- [Integrability of Gaussian moments of bounded data](../../../../real-functions/integration/evaluations-of-definite-and-improper-integrals/gaussian-integrals-with-exponential-weights/integrable-gaussian-moment.md): integrability of $v^qe^{-v^2}$ for $q=1,2,3$.
- [Evaluating a generalised exponential moment](../../../../special-functions/gamma-function/a-gamma-integral-with-a-power-in-the-exponential/evaluating-a-generalised-exponential-moment.md): $\int_0^\infty v^qe^{{-v^2}}dv=\Gamma((q+1)/2)/2$ for $q=1,2,3$.
- $\Gamma(1)=1$ and $\Gamma(1/2)=\sqrt\pi$ (Mathlib, `Real.Gamma_one`, `Real.Gamma_one_half_eq`).
- [Recurrence of the gamma function](../../../../special-functions/gamma-function/gamma-function-recurrence.md): $\Gamma(x+1)=x\Gamma(x)$ for $x>0$.

## Expansion

- Formalize the statement, derived here.

## Sources

- Derived here.
