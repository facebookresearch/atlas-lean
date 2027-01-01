# Spectral resolution of a self-adjoint unitary

Let $H$ be a complex Hilbert space and $U$ a bounded operator on $H$ with $U^*=U$ and $U^2=I$. Put $P_+=(I+U)/2$ and $P_-=(I-U)/2$. Then $P_+$ and $P_-$ are orthogonal projections with $P_++P_-=I$ and $P_+P_-=0$, and their ranges are $\ker(U-I)$ and $\ker(U+I)$. The spectrum of $U$ is contained in $\{-1,1\}$; it contains $1$ exactly when $P_+\ne0$ and $-1$ exactly when $P_-\ne0$. The spectral measure of $U$, the unique projection-valued measure $P_U$ on $\mathbb R$ with $U=\int\lambda\,dP_U(\lambda)$, is

$$
P_U(E)=\mathbf 1_E(1)\,P_++\mathbf 1_E(-1)\,P_-
$$

for every Borel set $E\subseteq\mathbb R$.

## Depends on

- [Adjoint of a bounded operator between Hilbert spaces](../../bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md): the adjoint $U^*$.
- The spectrum of a bounded operator $T$: the complex $\lambda$ for which $T-\lambda I$ has no bounded inverse (plain text).
- [Projection-valued measures on a Hilbert space](../spectral-measures-and-integrals/projection-valued-measures.md): projection-valued measures on $\mathbb R$.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md): the spectral measure of a self-adjoint operator and its uniqueness.

## Proof depends on

- [Closed subspaces as ranges of orthogonal projections](../../../hilbert-spaces/hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md): orthogonal projections as self-adjoint idempotents, with range orthogonal to kernel.
- [Projection onto the complementary orthogonal summand](../../../hilbert-spaces/hilbert-projection-theorem/projection-onto-the-complementary-summand.md): $I-P_+$ is the complementary orthogonal projection.
- [Point mass on a measurable set](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/dirac-measure.md): the coefficient measures of $P_U$ are combinations of the point masses at $1$ and $-1$.
- [Spectral integration against a projection-valued measure](../spectral-measures-and-integrals/spectral-integration-against-a-pvm.md): operators $g(P_U)$ defined through the coefficient measures, including the truncations of $\lambda$.
- [Integral against a scalar point-mass measure](../../../../MeasureTheory/signed-vector-measures/bounded-measurable-integration-against-complex-m/complex-integral-dirac.md): the integral of a bounded Borel function against $z\delta_a$ is $zf(a)$.
- [Additivity in the complex measure](../../../../MeasureTheory/signed-vector-measures/bounded-measurable-integration-against-complex-m/complex-integral-add-measure.md): integrals add over a sum of complex measures.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md): uniqueness of the spectral measure identifies the constructed measure with $P_U$.

## Expansion

- Formalize the statement, derived here.

## Sources

- Derived here.
