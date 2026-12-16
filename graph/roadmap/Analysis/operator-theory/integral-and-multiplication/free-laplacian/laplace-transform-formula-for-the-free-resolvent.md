# The free resolvent as a Laplace transform

Let $H_0=-\Delta$ on $H^2(\mathbb R^n)\subset L^2(\mathbb R^n)$, $n\ge1$, and use the resolvent convention $R_0(z)=(H_0-zI)^{-1}$. For $z\in\mathbb C$ with $\operatorname{Re}z<0$, the resolvent is the Laplace integral of the heat operators:

$$
R_0(z)=\int_0^\infty e^{tz}e^{-tH_0}\,dt.
$$

## Depends on

- [Fourier realization of the negative Laplacian](fourier-realization-of-the-negative-laplacian.md)
- [Self-adjointness of the free Laplacian](self-adjointness-of-the-free-laplacian.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md)
- [Spectral integration against a projection-valued measure](../../spectral-theory/spectral-integration-against-a-pvm.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Fourier realization of the negative Laplacian](fourier-realization-of-the-negative-laplacian.md)
- [Spectral integration against a projection-valued measure](../../spectral-theory/spectral-integration-against-a-pvm.md)
- [Bounded invertibility of the shifted free Laplacian](free-laplacian-resolvent-bounded-invertibility.md)
- [Parameter integration in the spectral functional calculus](spectral-parameter-integration.md)

## Expansion

- Prove that for every $z \in \mathbb C$ with $\operatorname{Re} z < 0$, every $r > 0$, and every $\psi \in L^2(\mathbb R^n)$, $\int_0^r e^{tz} e^{-tH_0}\psi\, dt = R_0(z)(I - e^{-r(H_0 - zI)})\psi$ (Teschl, 2014, Section 7.5, Equation (7.48), pp. 201–202).
- Prove that for every $z \in \mathbb C$ with $\operatorname{Re} z < 0$, $\lim_{r \to \infty} \|R_0(z) e^{-r(H_0 - zI)}\| = 0$ (Teschl, 2014, Section 7.5, Equation (7.48), p. 202).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014, §7.5, (7.48) and its justification, pp. 201–202; §2.4, (2.69)–(2.71), p. 83 (resolvent convention).
