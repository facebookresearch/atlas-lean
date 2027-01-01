# Lagrange identity on an interior subinterval

Let $I=(a,b)$ be an open interval, possibly unbounded. Let $1/p,q,r$ be real and locally integrable on $I$, with $1/p$ and $r$ positive almost everywhere. For complex functions $f,g$ suppose that $f,g$ and their quasi-derivatives $f^{[1]}=pf'$, $g^{[1]}=pg'$ have locally absolutely continuous representatives. Write $\tau u=(-(u^{[1]})'+qu)/r$ almost everywhere.

For $a<c<d<b$ the weighted integrals satisfy

$$
\int_c^d \overline{g}\,(\tau f)\,r\,dx
=W_c(\overline{g},f)-W_d(\overline{g},f)
+\int_c^d \overline{\tau g}\,f\,r\,dx.
$$

The bar denotes complex conjugation. The bilinear modified Wronskian here is $W_x(\overline{g},f)=\overline{g(x)}f^{[1]}(x)-\overline{g^{[1]}(x)}f(x)$, evaluated using the absolutely continuous representatives.

## Depends on

- [Sturm–Liouville expression with locally integrable coefficients](sturm-liouville-expression-with-locally-integrable-coefficients.md)
- [Modified Wronskian in quasi-derivatives](modified-wronskian-in-quasi-derivatives.md)
- [Absolutely continuous function on an interval](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Integration by parts for complex absolutely continuous functions](integration-by-parts-for-complex-absolutely-continuous-functions.md): use the pairs $(\overline g,f^{[1]})$ and $(f,\overline{g^{[1]}})$ on $[c,d]$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=230), 2nd ed., American Mathematical Society, Graduate Studies in Mathematics 157 (2014), §9.1, p. 217, (9.1) and conditions (i)–(iii); p. 218, (9.4)–(9.5) and the calculation introducing (9.4).
