# Multiplication representation of a bounded normal operator on a separable Hilbert space

Let $H$ be a separable complex Hilbert space and let $N$ be a bounded normal operator on $H$, so $N^*N=NN^*$. There exist a finite measure space $(M,\mu)$, an essentially bounded measurable complex function $z$ on $M$, and a unitary linear map $U:H\to L^2(M,\mu;\mathbb C)$ such that $UNU^{-1}$ is multiplication by $z$ and $UN^*U^{-1}$ is multiplication by $\overline z$.

This bounded-normal representation applies to the resolvent $R=(A+iI)^{-1}$ of a self-adjoint operator $A$ in the unbounded multiplication representation. The resolvent is normal; its adjoint is $(A-iI)^{-1}$. The operator is not assumed compact, self-adjoint or nonzero.

## Depends on

- [Multiplication operator on $L^2$](../integral-and-multiplication/multiplication-operators-on-l/lp-mul-clm.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Bounded Hilbert adjoints](../bounded-operators/hilbert-adjoint-operator.md)

## Proof depends on

- [Bounded self-adjoint spectral multiplication](spectral-theorem-for-bounded-self-adjoint-operat/bounded-self-adjoint-spectral-multiplica.md)
- [Scalar spectral measures of vectors](spectral-theorem-for-bounded-self-adjoint-operat/exists-spectral-measure.md)
- [Projection-valued measures](projection-valued-measures.md)
- [Spectral integration](spectral-integration-against-a-pvm.md)

## Proof outline

Use the commuting self-adjoint real and imaginary parts and their joint spectral projections. The joint construction is the proof of this statement; two unrelated self-adjoint multiplication representations do not by themselves give it.

## Sources

- Michael Reed and Barry Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*, revised and enlarged edition, Academic Press, 1980.
- John B. Conway, *A Course in Functional Analysis*, second edition, Springer, 1990.
- C. Remling, *Functional Analysis* lecture notes, Chapter 10, Theorem 10.7 (the bounded-normal multiplication representation).
