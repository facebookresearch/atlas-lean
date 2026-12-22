# Coefficient measures of coordinate multiplication

Let $\nu$ be a finite positive Borel measure on $\mathbb R$. Take $A$ to be multiplication by $t$ on the domain $\{u\in L^2(\nu):t u\in L^2(\nu)\}$ in the complex space $L^2(\mathbb R,\nu)$. This operator $A$ is self-adjoint. Write $P_A$ for its spectral resolution, and take the inner product linear in the second entry. For any $u,v\in L^2(\nu)$ the coefficient measure is given on each Borel set $B$ by

$$
\langle u,P_A(B)v\rangle=\int_B\overline{u(t)}\,v(t)\,d\nu(t).
$$

## Depends on

- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../spectral-measures-and-integrals/separable-unbounded-spectral-multiplication.md)
- [Projection-valued measures on a Hilbert space](../spectral-measures-and-integrals/projection-valued-measures.md)
- [Finite complex coefficient measure of a PVM](../spectral-measures-and-integrals/scalar-measure/scalar-measure.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)

## Proof depends on

- [Spectral projections of a real Borel multiplier](spectral-projections-of-a-real-multiplier.md), only the coordinate projection given by multiplication by the indicator of the Borel set.

## Expansion

- Prove that for a Borel function $g:\mathbb R\to\mathbb C$, the adjoint of multiplication by $g$ on $\{u\in L^2(\nu):gu\in L^2(\nu)\}$ is multiplication by $\overline g$ on the same domain (Teschl, 2014, §2.2, (2.22)–(2.27), pp. 68–69).
- Prove that multiplication by a real-valued Borel function on that domain is self-adjoint (Teschl, 2014, §2.2, p. 69).
- Define the inner product of $L^2(\nu)$ by $\langle u,v\rangle=\int\overline{u(t)}\,v(t)\,d\nu(t)$ (Teschl, 2014, §1.1, (1.3), p. 43).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014, §1.1, (1.3), p. 43; §3.1, (3.15), p. 101 (coefficient convention); §3.2, p. 111 and (3.64)–(3.66), p. 113. Self-adjointness on the maximal domain is the multiplication-operator example in §2.2, (2.22)–(2.27), pp. 68–69.
