# Laplace transforms of a constant and of a cosine

Let $C$ and $\omega$ be real constants. For every real $s > 0$ the one-sided [Laplace transforms](../../../harmonic-analysis/integral-transforms/laplace-transform/has-laplace.md) of the constant function $C$ and of $t \mapsto \cos(\omega t)$, viewed as complex-valued functions, converge at $s$, and

$$
\mathcal{L}\{C\}(s) = \frac{C}{s}, \qquad \mathcal{L}\{\cos(\omega t)\}(s) = \frac{s}{s^2 + \omega^2}.
$$

## Depends on

- [Laplace transform with a given value](../../../harmonic-analysis/integral-transforms/laplace-transform/has-laplace.md)

## Proof depends on

- [Integral of a decaying complex exponential](../../../real-functions/integration/evaluations-of-definite-and-improper-integrals/improper-integrals/integral-of-a-decaying-complex-exponential.md): the integrals of $e^{-st}$ and $e^{(-s \pm i\omega)t}$
- [Integrability of a decaying complex exponential](../../../real-functions/integration/evaluations-of-definite-and-improper-integrals/improper-integrals/integrability-of-a-decaying-complex-exponential.md): the integrability of these exponentials
- [Complex cosine](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-cosine.md): $\cos(\omega t)$ as the average of $e^{i\omega t}$ and $e^{-i\omega t}$
- [Complex cosine on the real axis](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/complex-cosine-on-the-real-axis.md): the real and complex cosines agree on the real line
- [Addition law for the complex exponential](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/addition-law-for-the-complex-exponential.md): $e^{-st} e^{\pm i\omega t} = e^{(-s \pm i\omega)t}$
- [Additivity of the integral of integrable functions](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md): the integral of the sum of the two exponentials
- [Homogeneity of the integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-smul.md): the factors $1/2$ and $C$
- [The sum of two integrable functions is integrable](../../../../MeasureTheory/integration/integrability-of-sums-and-constant-multiples/integrable-add.md): the integrability of that sum
- [Integrability of a constant left multiple](../../../../MeasureTheory/integration/integrability-of-sums-and-constant-multiples/integrable-const-mul.md): the integrability of the multiples by $1/2$ and by $C$

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), 6th ed., version 6.12 (11 December 2026), dual-licensed CC BY-NC-SA 4.0 and CC BY-SA 4.0, read under CC BY-SA 4.0: §6.1.1, Example 6.1.1, p. 294, for the transform of the constant $1$; Table 6.1, p. 295, for the entries $C$ and $\cos(\omega t)$, whose verification is Exercise 6.1.1 on the same page.
