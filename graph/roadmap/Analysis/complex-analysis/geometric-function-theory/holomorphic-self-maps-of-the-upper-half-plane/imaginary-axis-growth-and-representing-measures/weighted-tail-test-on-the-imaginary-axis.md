# Weighted tail test on the imaginary axis

Let $(a,b,\mu)$ represent $F$ and assume $b=0$. For every real $\gamma$ strictly between $0$ and $2$,

$$
\int_{\mathbb R}\frac{d\mu(\lambda)}{1+|\lambda|^\gamma}<\infty
\quad\Longleftrightarrow\quad
\int_1^\infty\frac{\operatorname{Im}F(iy)}{y^\gamma}\,dy<\infty.
$$

There is no assumption that $\mu(\mathbb R)$ itself is finite.

## Depends on

- [Real-line representing data of a Herglotz–Nevanlinna function](representing-data-on-the-real-line.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Lebesgue measure on the real line](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)

## Proof depends on

- [Imaginary-axis mass identity](imaginary-axis-mass-identity.md)
- [Imaginary-part bound and finite representing mass](imaginary-part-bound-and-finite-mass.md)
- [Tonelli's theorem for iterated integrals](../../../../../MeasureTheory/integration/iterated-integrals/lintegral-lintegral-swap.md)

## Expansion

Attach the separation of the compact part of the measure and the evaluation of the $y^{1-\gamma}/(\lambda^2+y^2)$ integral away from zero used in the proof of Lemma 3.30, §3.4, p. 127.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=139), 2nd ed., AMS Graduate Studies in Mathematics 157, §3.4, p. 127, Lemma 3.30, (3.113) and its proof.
