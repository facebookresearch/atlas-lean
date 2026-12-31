# Sharp lower bound for the weight of a trial state at an isolated eigenvalue

Let $A$ be self-adjoint on a separable complex Hilbert space with spectral measure $P$. Suppose $E$ is an eigenvalue and $\sigma(A)\cap(a,b)=\{E\}$ for real $a<E<b$. Let $u\in D(A)$ be a unit vector with $s=\langle u,Au\rangle\in(a,b)$ and write $v=\|(A-sI)u\|^2$. Then

$$
 \|P(\{E\})u\|^2\ \ge\ \max\!\left\{0,\frac{(s-a)(b-s)-v}{(E-a)(b-E)}\right\}.
$$

This is the best possible lower bound using only $a,b,E,s,v$: for every tuple arising under these hypotheses, a diagonal self-adjoint matrix and unit trial vector with the **same** tuple attain it. In particular, when $v\ge(s-a)(b-s)$ these data do not guarantee any positive weight at $E$, even though $E$ is known to be an eigenvalue.

## Depends on

- [Spectrum and eigenvalues of a closed operator](trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md)
- [Densely defined Hilbert operators and their adjoints](../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Projection-valued measures on a Hilbert space](../spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md)
- [Hilbert space](../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)

## Proof depends on

- [Spectral integration against a projection-valued measure](../spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)
- [The spectrum of a self-adjoint operator from its interval projections](../spectral-theory/spectrum-of-self-adjoint-operators/the-spectrum-from-projections-of-open-intervals.md): applied to $(a,E)$ and $(E,b)$.
- [First two spectral moments of a unit trial vector](first-two-spectral-moments-of-a-unit-trial-vector.md)
- [Monotonicity of the integral of integrable functions](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md): restrict to the complement of the two null intervals.
- [Integral of a constant](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-const.md)
- [Integral of a constant on a set](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md)
- [Integral of a nonnegative integrable function](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/of-real-integral-eq-lintegral-of-real.md)
- [Spectral weights of a finite real diagonal](spectral-weights-of-a-finite-real-diagonal.md)
- [Temple’s inequality for an isolated eigenvalue](trial-space-estimates-for-self-adjoint-operators/temple-inequality-for-an-isolated-eigenvalue.md): its two inequalities ensure the endpoint weights are nonnegative.
- [Lagrange interpolation over a field](../../../Algebra/polynomials/univariate-polynomial-arithmetic/lagrange-interpolation-over-a-field.md): take the three nodes $a,E,b$ over $\mathbb R$.
- [Real square root](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md): use the square roots of the weights as coordinates.

## Expansion

Integrate $(t-a)(b-t)$ against the trial vector's spectral measure. It is nonpositive off the gap, and the only possible mass inside is at $E$. For sharpness below the threshold $(s-a)(b-s)$, apply the first two moments to the three Lagrange basis polynomials at $a,E,b$. At or above the threshold, use just $a$ and $s+v/(s-a)$ for the mass while retaining $E$ as an eigenvalue of weight zero. Check the hypotheses of the cited comparison with Temple's inequality.

## Related topics

- [Residual bound on the angle to an eigenspace](../../numerical-analysis/numerical-linear-algebra/eigenvalue-error-bounds/eigenvector-angle-residual-bound.md): bounds the angle using only separation from the remaining eigenvalues; it does not give the sharp lower bound on the weight stated here.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=154), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §4.5, Theorem 4.16, (4.48)–(4.49), printed p. 142, for the setting: a self-adjoint operator, a unit trial vector in its domain with expectation $s$ and residual $(A-s)u$, and an eigenvalue that is the only point of the spectrum in an interval $(a,b)$ containing $s$. The main result is derived here.
