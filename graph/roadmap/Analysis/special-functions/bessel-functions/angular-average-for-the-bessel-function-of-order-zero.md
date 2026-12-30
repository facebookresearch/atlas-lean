# Angular average for the Bessel function of order zero

Let $J_0$ be the Bessel function of the first kind of order zero, with $J_0(0)=1$. Bessel’s integral representation, attributed to the NIST reference below, takes the following form for every $z\in\mathbb C$, including $z=0$:

$$
\frac{1}{2\pi}\int_0^{2\pi}\exp(-iz\cos\theta)\,d\theta
=J_0(z)=\sum_{k=0}^{\infty}\frac{(-1)^k}{(k!)^2}\left(\frac{z^2}{4}\right)^k.
$$

Here $i^2=-1$, the angle is measured in radians and the integral uses Lebesgue measure.

## Depends on

- [Bessel function of the first kind](bessel-j.md)
- [The recursive factorial function](../../../Combinatorics/elementary-enumeration/factorials-and-factorial-powers/the-recursive-factorial-function.md)
- [Power series of the exponential function](../elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md)
- [Complex cosine](../elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-cosine.md)
- [Complex cosine on the real axis](../elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/complex-cosine-on-the-real-axis.md)
- [Oriented interval integral](../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Lebesgue measure on the real line](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)

## Proof depends on

- [Reduction formula for integrals of cosine powers](../../real-functions/integration/evaluations-of-definite-and-improper-integrals/reduction-for-integrals-of-cosine-powers.md)
- [Complex exponential in real coordinates](../elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-in-real-coordinates.md)
- [Equality of unit-circle exponentials](../elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/equality-of-unit-circle-exponentials.md)
- [Modulus of the complex exponential](../elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/modulus-of-the-complex-exponential.md)
- [Complex derivative of sine](../elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/identities-for-complex-sine-and-cosine/complex-derivative-of-sine.md)
- [Integral of a derivative on an ordered interval](../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Additivity of the integral of integrable functions](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md)
- [Homogeneity of the integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-smul.md)
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Recurrence of the gamma function](../gamma-function/gamma-function-recurrence.md)
- [Integral of a decaying complex exponential](../../real-functions/integration/evaluations-of-definite-and-improper-integrals/improper-integrals/integral-of-a-decaying-complex-exponential.md), for $\Gamma(1)=1$.

## Expansion

- Check the angular-average identity against NIST DLMF §10.9, including the complex argument, the negative sign in the exponential and the full-turn convention.

## Sources

- NIST Digital Library of Mathematical Functions, §10.9 (not read; unverified), for Bessel’s integral representation of $J_0$. The convention here is a negative sign in the exponential and a full turn $[0,2\pi]$. The linked definition of the Bessel function of the first kind fixes the series convention, including its value at zero.
