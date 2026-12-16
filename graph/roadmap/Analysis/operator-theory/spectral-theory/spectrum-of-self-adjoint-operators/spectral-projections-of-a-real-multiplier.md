# Spectral projections of a real Borel multiplier

Let $\nu$ be a finite positive Borel measure on $\mathbb R$. On $L^2(\mathbb R,\nu;\mathbb C)$ let $A$ be multiplication by the coordinate $t$, with domain consisting of the functions $u$ for which $t\mapsto t u(t)$ is square integrable. This operator $A$ is self-adjoint. Let $h:\mathbb R\to\mathbb R$ be Borel measurable. For each Borel set $B\subseteq\mathbb R$, the spectral projection of $h(A)$ for $B$ acts by

$$
\bigl(P_{h(A)}(B)u\bigr)(t)=\mathbf 1_{h^{-1}(B)}(t)\,u(t)
\qquad (u\in L^2(\mathbb R,\nu;\mathbb C),\ \nu\text{-almost every }t).
$$

## Depends on

- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Densely defined Hilbert operators and their adjoints](../densely-defined-hilbert-operators-and-adjoints.md)
- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../spectral-measures-and-integrals/separable-unbounded-spectral-multiplication.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Projection-valued measures on a Hilbert space](../spectral-measures-and-integrals/projection-valued-measures.md)
- [Measurable scalar indicator function](../../../../MeasureTheory/measurable-spaces/pointwise-bounded-measurable-functions-and-unifo/indicator-const.md)
- [Multiplication operator on $L^2$](../../integral-and-multiplication/multiplication-operators-on-l/lp-mul-clm.md)

## Proof depends on

- [Spectral integration against a projection-valued measure](../spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)

## Expansion

- Prove that for a Borel function $g:\mathbb R\to\mathbb C$, the adjoint of multiplication by $g$ on $\{u\in L^2(\nu):gu\in L^2(\nu)\}$ is multiplication by $\overline g$ on the same domain (Teschl, 2014, §2.2, (2.22)–(2.27), pp. 68–69).
- Prove that multiplication by a real-valued Borel function on that domain is self-adjoint (Teschl, 2014, §2.2, p. 69).
- Prove that for a real Borel function $h$ and the image measure $h_*\nu(B)=\nu(h^{-1}(B))$, $\int g\,d(h_*\nu)=\int g\circ h\,d\nu$ for every bounded Borel function $g$ (Teschl, 2014, §3.2, (3.67)–(3.68), p. 113).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014, §3.2, p. 111 (finite Borel measure), and p. 113, (3.64) and (3.67)–(3.69). Self-adjointness on the maximal domain is the multiplication-operator example in §2.2, (2.22)–(2.27), pp. 68–69.
