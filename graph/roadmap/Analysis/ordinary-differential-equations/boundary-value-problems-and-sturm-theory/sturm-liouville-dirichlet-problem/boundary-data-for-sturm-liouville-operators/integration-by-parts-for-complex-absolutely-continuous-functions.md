# Integration by parts for complex absolutely continuous functions

Let $c<d$ be real numbers and let $u,v:[c,d]\to\mathbb C$ be absolutely continuous. With derivatives in the real variable taken almost everywhere and with Lebesgue integrals, one has

$$
\int_c^d u(x)v'(x)\,dx
= u(d)v(d)-u(c)v(c)-\int_c^d u'(x)v(x)\,dx.
$$

The products are bilinear: neither factor is conjugated.

## Depends on

- [Absolutely continuous function on an interval](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): take the derivative over $\mathbb R$ and evaluate it at $1$.
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Lebesgue measure on the real line](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)

## Proof depends on

- [Fundamental theorem of calculus for absolutely continuous functions](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): recover each real and imaginary component from its initial value and the integral of its derivative on $[c,x]$.
- [Product rule in integral form](../../../linear-systems-and-fundamental-matrices/add-integral-mul-add-integral.md): use the real formula for each pair of components.
- [Continuous linear maps commute with interval integrals](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/interval-integrals/continuous-linear-maps-commute-with-interval-integrals.md): take real and imaginary parts under the integrals.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=107), 2nd ed., American Mathematical Society, Graduate Studies in Mathematics 157 (2014), §2.7, p. 95, (2.117)–(2.119).
