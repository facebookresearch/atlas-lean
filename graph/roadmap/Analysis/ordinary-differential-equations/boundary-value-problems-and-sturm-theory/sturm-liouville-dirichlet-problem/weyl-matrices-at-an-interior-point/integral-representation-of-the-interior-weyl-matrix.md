# Integral representation of the interior Weyl matrix

For nonreal $z$, let $R(\lambda)\,d\mu(\lambda)$ be the matrix spectral measure for the real fundamental pair normalized at the chosen interior point. Then

$$M(z)=D+\int_{\mathbb R}\left(\frac1{\lambda-z}-\frac{\lambda}{1+\lambda^2}\right)R(\lambda)\,d\mu(\lambda),$$

$$D=\operatorname{Re}M(i),\qquad \int_{\mathbb R}\frac{R(\lambda)}{1+\lambda^2}\,d\mu(\lambda)=\operatorname{Im}M(i).$$

Here the integrals are entrywise; $D$ has real entries, and the real and imaginary parts of a matrix $B$ mean $(B+B^*)/2$ and $(B-B^*)/(2i)$ respectively.

## Depends on

- [Matrix from the left and right Weyl coefficients](matrix-from-the-left-and-right-weyl-coefficients.md)
- [Two-component spectral transform with trace-one weight](two-component-spectral-transform-with-trace-one-weight.md)
- [Adjoint of a bounded operator between Hilbert spaces](../../../../operator-theory/bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Green kernel traces for the interior Weyl matrix](green-kernel-traces-for-the-interior-weyl-matrix.md): the kernel and its endpoint derivatives give the matrix entries whose imaginary parts are compared.

## Expansion

Attach the spectral images of the Green row and its quasi-derivative (Lemma 9.29, (9.106), p. 247) and the comparison of imaginary parts in Theorem 9.30, pp. 247–248.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=259), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.6, Theorem 9.30, (9.107)–(9.109) and proof, pp. 247–248; §9.3, scalar representation argument after (9.65), p. 237.
