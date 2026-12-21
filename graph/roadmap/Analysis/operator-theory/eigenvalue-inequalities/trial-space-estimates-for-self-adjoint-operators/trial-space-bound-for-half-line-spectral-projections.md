# Trial-space bound for half-line spectral projections

Let $A$ be a self-adjoint operator on a separable complex Hilbert space $H$. Denote its spectral projections by $P_A$, its quadratic form by $q_A$, and the domain of this form by $Q(A)$.

Fix $a\in\mathbb R$ and linearly independent vectors $v_1,\ldots,v_k\in Q(A)$. Let $L$ be their span.

- If $q_A(u)<a\|u\|^2$ for every nonzero $u\in L$, then the range of $P_A((-\infty,a))$ has dimension at least $k$.
- If $q_A(u)>a\|u\|^2$ for every nonzero $u\in L$, then the range of $P_A((a,\infty))$ has dimension at least $k$.

## Depends on

- [Spectral form domain and quadratic form of a self-adjoint operator](spectral-form-domain-of-a-self-adjoint-operator.md)
- [Hilbert space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Densely defined Hilbert operators and their adjoints](../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)
- [Dimension of a finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimension.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Projection-valued measures on a Hilbert space](../../spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Spectral integration against a projection-valued measure](../../spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)

## Proof depends on

- [Finite complex coefficient measure of a PVM](../../spectral-theory/spectral-measures-and-integrals/scalar-measure/scalar-measure.md)
- [Monotonicity of the integral of integrable functions](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md)
- [Rank–nullity theorem](../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014, §4.5, Theorem 4.15(i), (4.44)–(4.45), p. 141, with proof on p. 142; §3.1, (3.52)–(3.53), p. 109 (the form on its spectral domain). The standing separability convention is in §1.2, p. 48.
