# Uniform bound on truncated oscillatory Abel integrals

Let $0<\beta<1$ and $\omega>0$. For all real $0\le A\le B<\infty$,

$$
\left|\int_A^Br^{\beta-1}e^{i\omega r}\,dr\right|\le\Bigl(2+\frac1\beta\Bigr)\,\omega^{-\beta} ,
$$

and the same bound holds with $e^{-i\omega r}$, the integral being its complex conjugate. The constant depends only on $\beta$, not on $A$, $B$ or $\omega$.

## Depends on

- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Change of variables on an injective differentiable image](../../../../real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md): the substitution $x=\omega r$ in the signed integral.
- [The interval integral of the product rule](../../../../real-functions/integration/integration-of-the-derivative-of-a-product/the-interval-integral-of-the-product-rule.md): when $b>a'=\max(a,1)$, integration by parts against $e^{ix}/i$ on $[a',b]$; otherwise the part above $1$ is empty.
- [The complex exponential is holomorphic and equal to its own derivative](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md): the derivative of $e^{ix}/i$ is $e^{ix}$.
- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): $\int_0^1x^{\beta-1}dx=1/\beta$ and, for $1\le a'<b$, $\int_{a'}^bx^{\beta-2}dx=(a'^{\beta-1}-b^{\beta-1})/(1-\beta)$.
- [Continuous linear maps commute with interval integrals](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/interval-integrals/continuous-linear-maps-commute-with-interval-integrals.md): conjugation, a continuous real-linear map, commutes with the interval integral, which gives the bound for $e^{-i\omega r}$.
- [Complex exponential in real coordinates](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-in-real-coordinates.md): $|e^{ix}|=1$ for real $x$, with the next page.
- [Sum of squares of complex sine and cosine](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/sum-of-squares-of-complex-sine-and-cosine.md): $\cos^2x+\sin^2x=1$.
- [Norm of an integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): bounds the modulus of each integral by the integral of the modulus.

## Expansion

- Formalize the bound, derived here.

## Sources

- Derived here.
