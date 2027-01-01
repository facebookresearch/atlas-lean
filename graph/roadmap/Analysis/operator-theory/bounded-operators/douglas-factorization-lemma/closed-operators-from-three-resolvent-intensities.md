# Closed operators from three resolvent intensities

Let $T$ be a closed densely defined operator on a nonzero complex Hilbert space $H$, with no symmetry assumption. At each of three known noncollinear points $z_0,z_1,z_2$ in its resolvent set, measure

$$I_j(x)=\|(T-z_jI)^{-1}x\|^2\qquad(x\in H).$$

These three **input-labeled** functions determine $T$, including its domain. They are not just the three operator norms of its resolvents. Even arbitrarily many shifts confined to one straight line can fail to distinguish two scalar operators.

**Range test and reconstruction.** Express the readings as $I_j(x)=\langle x,G_jx\rangle$, with the inner product linear in its second argument. The $G_j$ must be bounded nonnegative injective operators. If proposed functions do not have this form, reject them. For proposed $G_j$ of this form put $C_j=G_j^{1/2}$, $C=C_0$ and $d_j=z_j-z_0$. Apply these tests:

1. Require $\operatorname{ran}C_0=\operatorname{ran}C_1=\operatorname{ran}C_2$ as actual sets. Equivalently, for each $j=1,2$ require $a_jG_0\le G_j\le b_jG_0$ for some $0<a_j\le b_j<\infty$. Let $K_j$ be the unique bounded factor $C=C_j K_j$. Then $K_j$ is boundedly invertible.
2. For $j=1,2$ form the bounded operators and scalar

$$D_j=K_j^*K_j,\qquad E_j=I+|d_j|^2G_0-D_j,\qquad \Delta=d_1\bar d_2-d_2\bar d_1\ne0.$$

Compute $X=(\bar d_2 E_1-\bar d_1 E_2)/\Delta$. Require $XX^*=G_0$ and $\ker X=0$. This gives a unique unitary $U$ with $X=CU$.
3. Require that $U-\bar d_j C$ be onto for $j=1,2$. In this test the two operators are already bounded below, so one can instead test that their adjoints have zero kernel.

All the tests together are necessary and sufficient. The recovered base resolvent is $UC$, **not** $CU$. The recovered operator and its domain are

$$T=z_0 I+C^{-1}U^*,\qquad D(T)=U\operatorname{ran}C,\qquad D(T^*)=\operatorname{ran}C.$$

Here $C^{-1}$ is only defined on its actual range; that range need not be closed.

**Bounded-band stability.** At shifts $0,1,i$, for any two bounded candidates $T,S$ of norms at most $M$ with all three shifts in both resolvent sets, put $\epsilon=\max_j\|G_j(T)-G_j(S)\|$. Then

$$\|T-S\|\le 2(M+1)^4\epsilon.$$

More generally a fixed noncollinear triple admits the bound $2(|d_1|+|d_2|)(M+\max_j|z_j|)^4\epsilon/|\Delta|$. Neither bound assumes commutation between the candidates or their Gram operators. At $0,1,i$ no uniform Lipschitz constant smaller than $(M^2-1)^2/2$ works for $M>1$, even in one dimension. Thus the power four is necessary; the numerical upper constant is not asserted optimal.

## Depends on

- [Closedness of a partial linear map](../../spectral-theory/partial-hilbert-operators/closed-partial-linear-map.md): the class of operators $T$.
- [Spectrum and eigenvalues of a closed operator](../../eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md): the resolvent set containing the three shifts.
- [Adjoint of a bounded operator between Hilbert spaces](../adjoints-projections-and-block-operators/hilbert-adjoint-operator.md): the adjoints $K_j^*$, $X^*$ and $U^*$, and unitarity of $U$.
- [Positive operator on a real or complex inner product space](../positive-operator-hilbert.md): the nonnegative operators $G_j$, their square roots $C_j$ and the order $a_jG_0\le G_j\le b_jG_0$.

## Proof depends on

- [Douglas' lemma: range inclusion iff factorization](range-le-iff-exists-factorization.md): the factors $K_j$ in step 1.
- [Douglas' lemma: range inclusion iff majorization](range-le-iff-majorization.md): the equivalence of the two forms of step 1.
- [Polar decomposition of a closed densely defined operator](../../spectral-theory/spectral-measures-and-integrals/polar-decomposition-of-closed-operators.md): the unitary polar factors of the resolvents and of $X^*$.
- [The adjoint of a partial linear map](../../spectral-theory/partial-hilbert-operators/adjoint-of-a-partial-linear-map.md): the adjoint domain $D(T^*)$.
- [Adjoint preserves the operator norm](norm-adjoint.md): the stability estimate.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=95), §2.4, (2.69)–(2.73), printed p. 83, for the resolvent set and the resolvent of a closed operator. The main result is derived here.

## Expansion

A good expansion links:

- The nonnegative square root of a nonnegative bounded operator, used for $C_j=G_j^{1/2}$: [Positive elements are the squares of positive elements](../../../operator-algebras/banach-algebras-and-functional-calculus/powers-and-square-roots-of-positive-operators/nonneg-iff-exists-nonneg-and-eq-mul-self.md) and [Positive square roots are unique](../../../operator-algebras/banach-algebras-and-functional-calculus/powers-and-square-roots-of-positive-operators/mul-self-eq-mul-self-iff.md).
- Polarization for operators: two bounded operators on a complex Hilbert space with the same quadratic form are equal.
- The kernel of the adjoint of a bounded operator is the orthogonal complement of its range.
- Bounded-below operators: a bounded operator with $\|Bx\|\ge c\|x\|$, $c>0$, has closed range, is onto exactly when its adjoint is injective, and then has a bounded inverse.
- The adjoint of the inverse of a bounded injective operator with dense range, and the resolvent of the adjoint, $((T-zI)^{-1})^*=(T^*-\bar zI)^{-1}$ (Teschl, §2.4, (2.69)–(2.73), printed p. 83).
- Left polar factorization: a bounded $X$ with $XX^*=G$, $\ker G=0$ and $\ker X=0$ equals $G^{1/2}U$ for a unique unitary $U$.
