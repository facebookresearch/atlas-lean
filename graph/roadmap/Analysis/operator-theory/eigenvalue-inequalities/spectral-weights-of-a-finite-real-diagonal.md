# Spectral weights of a finite real diagonal

Let $d_1,\ldots,d_n$ be real numbers, $n\ge1$. On $\mathbb C^n$ with its usual inner product the diagonal matrix $D=\operatorname{diag}(d_1,\ldots,d_n)$ is self-adjoint and its spectrum consists precisely of the entries $d_i$, each an eigenvalue. Its spectral projection for a real Borel set $B$ keeps the coordinates with $d_i\in B$ and zeros the rest. Thus for every $u\in\mathbb C^n$,

$$\|P_D(B)u\|^2=\sum_{i:\ d_i\in B}|u_i|^2.$$

Equal entries contribute together, even if some coordinates of $u$ vanish.

## Depends on

- [Spectrum and eigenvalues of a closed operator](trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md)
- [Densely defined Hilbert operators and their adjoints](../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Projection-valued measures on a Hilbert space](../spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md)
- [Hilbert space](../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Diagonal operator on ℓ²](../integral-and-multiplication/diagonal-operators/diagonal-clm.md)
- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)

## Proof depends on

- [Self-adjoint diagonal operators on $\ell^2$](../integral-and-multiplication/diagonal-operators/is-self-adjoint-diagonal-clm-iff.md): all entries are real.
- [Inner product on a finite ℓ² product of inner product spaces](../../hilbert-spaces/hilbert-direct-sum-finite.md)
- [Spectrum of a diagonal operator](../integral-and-multiplication/diagonal-operators/spectrum-diagonal-clm.md)
- [Spectral integration against a projection-valued measure](../spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)
- [Scalar coefficient identity of the spectral integral](../spectral-theory/spectral-measures-and-integrals/integral/inner-spectral-integral-apply.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md): uniqueness of the representing projection-valued measure.

## Expansion

Group coordinates with the same diagonal entry. Verify that the resulting projections are countably additive and represent the diagonal matrix by spectral integration.

## Sources

Derived here from the linked results.
