# First two spectral moments of a unit trial vector

Let $A$ be self-adjoint on a separable complex Hilbert space with spectral measure $P$. For a unit vector $u\in D(A)$ the set function $\mu(B)=\|P(B)u\|^2$ on the Borel sets of $\mathbb R$ is a probability measure with finite moments

$$\int t\,d\mu(t)=\langle u,Au\rangle,\qquad \int t^2\,d\mu(t)=\|Au\|^2.$$

No membership in $D(A^2)$ is assumed.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Projection-valued measures on a Hilbert space](../spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md)
- [Hilbert space](../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Expectation of a state in a spectral subspace](expectation-of-a-state-in-a-spectral-subspace.md): take $S=\mathbb R$ for the first moment.
- [Spectral integration against a projection-valued measure](../spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)
- [Finite complex coefficient measure of a PVM](../spectral-theory/spectral-measures-and-integrals/scalar-measure/scalar-measure.md)
- [Scalar coefficient identity of the spectral integral](../spectral-theory/spectral-measures-and-integrals/integral/inner-spectral-integral-apply.md)
- [Product preservation by spectral integration](../spectral-theory/spectral-measures-and-integrals/integral-representation/spectral-integral-mul.md)
- [Adjoint preservation by spectral integration](../spectral-theory/spectral-measures-and-integrals/integral-representation/spectral-integral-star.md)
- [Cauchy–Schwarz inequality in an inner product space](../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Constant functions are integrable on a finite measure space](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integrable-const.md)
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Expansion

Apply the bounded spectral calculus to $t\mathbf 1_{|t|\le n}$ and its square. Pass to the limit in the inner product and the squared norm separately. The domain condition supplies integrability of $t^2$, not of $t^4$.

## Sources

Derived here from the linked results.
