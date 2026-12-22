# Recognizing a finite-measure Borel transform

Let $F$ be a Herglotz–Nevanlinna function on $\mathbb C_+$. There is a positive Borel measure $\mu$ on $\mathbb R$ with $\mu(\mathbb R)<\infty$ for which

$$
F(z)=\int_{\mathbb R}\frac{1}{\lambda-z}\,d\mu(\lambda)\qquad (z\in\mathbb C_+)
$$

if and only if there is a finite $M\ge0$ such that $|F(iy)|\le M/y$ for every $y>0$. This bound concerns the full modulus, rather than just the imaginary part.

## Depends on

- [Herglotz–Nevanlinna functions on the upper half-plane](herglotz-nevanlinna-functions.md)
- [Measure](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Borel σ-algebra](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Real-line representing data of a Herglotz–Nevanlinna function](representing-data-on-the-real-line.md)
- [Imaginary-part bound and finite representing mass](imaginary-part-bound-and-finite-mass.md)
- [Removing the compensator for a finite representing measure](finite-measure-form-and-real-constant.md)
- [Sectorial asymptotics for finite representing mass](sectorial-asymptotics-for-finite-mass.md)
- [Norm of an integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md)

## Expansion

- Prove that every Herglotz–Nevanlinna function has [real-line representing data](representing-data-on-the-real-line.md) (Teschl, 2014, Theorem 3.20, pp. 121–122).
- Prove that the Borel transform $F(z)=\int_{\mathbb R}(\lambda-z)^{-1}\,d\mu(\lambda)$ of a finite nonzero positive Borel measure $\mu$ on $\mathbb R$ is a Herglotz–Nevanlinna function with $|F(z)|\le\mu(\mathbb R)/\operatorname{Im}z$ for every $z\in\mathbb C_+$ (Teschl, 2014, Theorem 3.9, p. 112).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=135), 2nd ed., AMS Graduate Studies in Mathematics 157, §3.4, p. 123, Theorem 3.22, (3.103), and the preceding observation about the real constant; §3.2, p. 112, (3.62)–(3.63) for the forward transform estimate.

## Related topics

- [Stieltjes transform of a probability measure](../../../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/stieltjes-transform-and-inversion.md)
