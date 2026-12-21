# Trial-space bound for interval spectral projections

Let $A$ be self-adjoint on a separable complex Hilbert space $H$ and denote its spectral projection on a Borel set $S$ by $P_A(S)$. Choose real numbers $a<b$. Write $m=(a+b)/2$ for their midpoint and $h=(b-a)/2$ for the half-width of the interval.

Let $v_1,\ldots,v_k$ be linearly independent vectors in the operator domain $D(A)$. Suppose that every nonzero vector $u$ in their span satisfies

$$\|Au-mu\|<h\|u\|.$$

Then $\dim\operatorname{Ran}P_A((a,b))\ge k$.

## Depends on

- [Hilbert space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Densely defined Hilbert operators and their adjoints](../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)
- [Dimension of a finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimension.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Projection-valued measures on a Hilbert space](../../spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)

## Proof depends on

- [Trial-space bound for half-line spectral projections](trial-space-bound-for-half-line-spectral-projections.md)
- [Spectral form domain and quadratic form of a self-adjoint operator](spectral-form-domain-of-a-self-adjoint-operator.md)
- [Spectral integration against a projection-valued measure](../../spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)

## Expansion

Attach the form and spectral projection identities for the shifted square used in the proof of Theorem 4.15(ii) (Teschl, §3.1, (3.30), p. 104, and §3.2, (3.69), p. 113).

## Related topics

- [Residual bound on an eigenvalue-free interval around a Rayleigh quotient](../../../numerical-analysis/numerical-linear-algebra/eigenvalue-error-bounds/rayleigh-quotient-residual-lemma.md): the one-vector Hermitian matrix case, expressed as a residual bound for a gap in the spectrum.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014, §4.5, Theorem 4.15(ii), (4.46)–(4.47) and proof, p. 142 (the shared hypotheses begin on p. 141). The standing separability convention is in §1.2, p. 48.
