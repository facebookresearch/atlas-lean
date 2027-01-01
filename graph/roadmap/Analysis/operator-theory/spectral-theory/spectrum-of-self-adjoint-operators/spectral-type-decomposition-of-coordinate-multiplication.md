# Spectral type decomposition of coordinate multiplication

Let $\nu$ be a finite positive Borel measure on $\mathbb R$. Write $\nu_{\mathrm{ac}},\nu_{\mathrm{sc}},\nu_{\mathrm{pp}}$ for its absolutely continuous, singular continuous and pure point parts relative to Lebesgue measure. On $L^2(\nu)=L^2(\mathbb R,\nu;\mathbb C)$ let $A$ be multiplication by $t$ on the domain $\{u\in L^2(\nu):tu\in L^2(\nu)\}$. This operator $A$ is self-adjoint. Choose disjoint Borel sets $S_j$ carrying the respective measures $\nu_j$, for $j\in\{\mathrm{ac},\mathrm{sc},\mathrm{pp}\}$. Multiplication by $\mathbf 1_{S_j}$ gives the projections of the orthogonal decomposition

$$
L^2(\nu)=L^2(\nu_{\mathrm{ac}})\oplus L^2(\nu_{\mathrm{sc}})\oplus L^2(\nu_{\mathrm{pp}}).
$$

Here a summand is identified with functions on its carrier, extended by zero. In this decomposition $A$ acts as the direct sum of coordinate multiplication on the three spaces, each with its square-integrability domain.

## Depends on

- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../spectral-measures-and-integrals/separable-unbounded-spectral-multiplication.md)
- [Absolutely continuous, singular continuous and pure point spectral subspaces](spectral-subspaces-of-the-three-measure-types.md)
- [Lebesgue decomposition of a measure](../../../../MeasureTheory/signed-vector-measures/absolute-continuity-and-decomposition-of-vector/radon-nikodym-theorem-for-signed-measures/lebesgue-decomposition-of-a-measure.md)
- [Lebesgue measure on the real line](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [A complete subspace has an orthogonal projection](../../../hilbert-spaces/of-complete-space.md)
- [Measurable scalar indicator function](../../../../MeasureTheory/measurable-spaces/pointwise-bounded-measurable-functions-and-unifo/indicator-const.md)
- [Multiplication operator on $L^2$](../../integral-and-multiplication/multiplication-operators-on-l/lp-mul-clm.md)
- [Inner product on a finite ℓ² product of inner product spaces](../../../hilbert-spaces/hilbert-direct-sum-finite.md)

## Proof depends on

- [Spectral projections of a real Borel multiplier](spectral-projections-of-a-real-multiplier.md)
- [Lebesgue decomposition theorem](../../../../MeasureTheory/absolute-continuity-densities/lebesgue-decomposition-of-measures/have-lebesgue-decomposition-of-sigma-finite.md)

## Expansion

- Prove that for a Borel function $g:\mathbb R\to\mathbb C$, the adjoint of multiplication by $g$ on $\{u\in L^2(\nu):gu\in L^2(\nu)\}$ is multiplication by $\overline g$ on the same domain (Teschl, 2014, §2.2, (2.22)–(2.27), pp. 68–69).
- Prove that multiplication by a real-valued Borel function on that domain is self-adjoint (Teschl, 2014, §2.2, p. 69).
- Prove that the singular part $\nu_{\mathrm s}$ of $\nu$ is $\nu_{\mathrm{sc}}+\nu_{\mathrm{pp}}$ with $\nu_{\mathrm{sc}}$ continuous and $\nu_{\mathrm{pp}}$ a countable sum of point masses (stated without proof in Teschl, 2014, §3.2, (3.75), p. 115).
- Prove that $\nu_{\mathrm{ac}}$, $\nu_{\mathrm{sc}}$ and $\nu_{\mathrm{pp}}$ have pairwise disjoint Borel carriers (stated without proof in Teschl, 2014, §3.2, p. 115).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014, §3.2, p. 111, (3.64), p. 113 and (3.74)–(3.77), pp. 114–115; §2.5, (2.97), p. 89 (direct-sum domain). Self-adjointness on the maximal domain is the multiplication-operator example in §2.2, (2.22)–(2.27), pp. 68–69.
