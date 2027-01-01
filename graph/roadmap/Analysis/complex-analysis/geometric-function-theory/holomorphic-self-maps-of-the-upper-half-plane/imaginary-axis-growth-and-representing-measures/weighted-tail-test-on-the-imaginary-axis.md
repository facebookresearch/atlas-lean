# Weighted tail test on the imaginary axis

Let $(a,b,\mu)$ represent $F$ and assume $b=0$. For every real $\gamma$ strictly between $0$ and $2$,

$$
\int_{\mathbb R}\frac{d\mu(\lambda)}{1+|\lambda|^\gamma}<\infty
\quad\Longleftrightarrow\quad
\int_1^\infty\frac{\operatorname{Im}F(iy)}{y^\gamma}\,dy<\infty.
$$

Both integrals are nonnegative Lebesgue integrals with values in $[0,\infty]$; the total mass $\mu(\mathbb R)$ need not be finite.

The test also covers the convention that asks only for $\operatorname{Im}F\ge0$ on $\mathbb C_+$. Let $F$ be given by the representation formula with $b=0$. If $\mu\ne0$, then

$$
\operatorname{Im}F(z)=\operatorname{Im}z\int_{\mathbb R}\frac{d\mu(\lambda)}{|\lambda-z|^2}>0\qquad(z\in\mathbb C_+),
$$

so $F$ is a Herglotz–Nevanlinna function in the strict convention as well. If $\mu=0$, then $F$ is the real constant $a$, and both integrals are $0$.

## Depends on

- [Real-line representing data of a Herglotz–Nevanlinna function](representing-data-on-the-real-line.md)
- [Lower Lebesgue integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md): either side of the test can be infinite.
- [Real power of a real number](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md): the exponent $\gamma$ is real and the bases are nonnegative.
- [Lebesgue measure on the real line](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)

## Proof depends on

- [Imaginary-axis mass identity](imaginary-axis-mass-identity.md)
- [Imaginary-part bound and finite representing mass](imaginary-part-bound-and-finite-mass.md)
- [σ-finite measure](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/sigma-finite.md): the weighted mass condition gives finite mass on each bounded interval, so the real line has a countable cover of finite mass.
- [Tonelli's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)

## Expansion

Attach the compact–tail split, the comparison between the height integrals starting at zero and at one on the tail, and the evaluation of the full kernel integral used for (3.113) in Teschl’s proof of Lemma 3.30, p. 127.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=139), 2nd ed., AMS Graduate Studies in Mathematics 157, §3.4, p. 127, Lemma 3.30, (3.113) and its proof.
