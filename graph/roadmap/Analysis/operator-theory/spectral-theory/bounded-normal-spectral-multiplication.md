# Multiplication representation of a bounded normal operator on a separable Hilbert space

Let $H$ be a separable complex Hilbert space and let $N$ be a bounded normal operator on $H$, so $N^*N=NN^*$. There exist a finite measure space $(M,\mu)$, an essentially bounded measurable complex function $z$ on $M$, and a unitary linear map $U:H\to L^2(M,\mu;\mathbb C)$ such that $UNU^{-1}$ is multiplication by $z$ and $UN^*U^{-1}$ is multiplication by $\overline z$.

This bounded-normal representation applies to the resolvent $R=(A+iI)^{-1}$ of a self-adjoint operator $A$ in the unbounded multiplication representation. The resolvent is normal; its adjoint is $(A-iI)^{-1}$. The operator is not assumed compact, self-adjoint or nonzero.

## Depends on

- [Multiplication operator on $L^2$](../integral-and-multiplication/multiplication-operators-on-l/lp-mul-clm.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Bounded Hilbert adjoints](../bounded-operators/operators-on-hilbert-space/adjoints-of-bounded-operators/hilbert-adjoint-operator.md)

## Proof depends on

- [Bounded self-adjoint spectral multiplication](spectral-theorem-for-bounded-self-adjoint-operat/bounded-self-adjoint-spectral-multiplica.md)
- [Scalar spectral measures of vectors](spectral-theorem-for-bounded-self-adjoint-operat/exists-spectral-measure.md)
- [Projection-valued measures](projection-valued-measures.md)
- [Spectral integration](spectral-integration-against-a-pvm.md)

## Proof outline

Use the commuting self-adjoint real and imaginary parts and their joint spectral projections. The joint construction is the proof of this statement; two unrelated self-adjoint multiplication representations do not by themselves give it.

## Sources

- John B. Conway, *A Course in Functional Analysis*, second edition, Graduate Texts in Mathematics 96, Springer, 1990, Chapter IX, §4, Theorem 4.6 and Proposition 4.7: a bounded normal operator is represented by an essentially bounded multiplier, with a σ-finite representing measure when the Hilbert space is separable.

**Finite-measure reweighting.** This is a consequence of the σ-finite representation. Partition $M$ into measurable sets $E_n$ of finite measure and put $w=\sum_{n\ge1}2^{-n}(1+\mu(E_n))^{-1}1_{E_n}$. Then $w>0$ and $\nu=w\mu$ is finite. The unitary $V:L^2(\mu)\to L^2(\nu)$ given by $Vh=w^{-1/2}h$ preserves the multiplication symbol and its essential boundedness. This supplies the finite measure in the statement; it is not an additional hypothesis on the operator.
