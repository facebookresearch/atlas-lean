# The free resolvent as a Laplace transform

Let $H_0=-\Delta$ on $H^2(\mathbb R^n)\subset L^2(\mathbb R^n)$, $n\ge1$, and use the resolvent convention $R_0(z)=(H_0-zI)^{-1}$. For $z\in\mathbb C$ with $\operatorname{Re}z<0$, the resolvent is the Laplace integral of the heat operators:

$$
R_0(z)=\int_0^\infty e^{tz}e^{-tH_0}\,dt.
$$

## Depends on

- [Fourier realization of the negative Laplacian](fourier-realization-of-the-negative-laplacian.md)
- [Self-adjointness of the free Laplacian](self-adjointness-of-the-free-laplacian.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Spectral integration against a projection-valued measure](../../spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Fourier realization of the negative Laplacian](fourier-realization-of-the-negative-laplacian.md)
- [Spectral integration against a projection-valued measure](../../spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)

## Expansion

Attach the bounded invertibility of $H_0-z$ for $\operatorname{Re}z<0$ from the Fourier realization (Teschl, §7.3, Theorem 7.17 and (7.32), p. 198), and integration in the spectral parameter calculus as used for the truncated time integral (§4.1, Lemma 4.1, pp. 133–134).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014, §7.5, (7.48) and its justification, pp. 201–202; §2.4, (2.69)–(2.71), p. 83 (resolvent convention).
