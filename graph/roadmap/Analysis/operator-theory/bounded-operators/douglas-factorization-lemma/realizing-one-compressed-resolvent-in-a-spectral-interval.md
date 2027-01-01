# Realizing one compressed resolvent in a spectral interval

Let $H\ne0$ be a complex Hilbert space. We are given a single bounded operator $T=X+iY$, with $X=(T+T^*)/2$ and $Y=(T-T^*)/(2i)$. Fix a real center $c$ and radius $r\ge0$. Is there a Hilbert space $\mathcal K$, an isometry $V:H\to\mathcal K$, and a bounded self-adjoint $A$ on $\mathcal K$ such that

$$T=V^*(A-iI)^{-1}V,\qquad \sigma(A)\subset[c-r,c+r]?$$

Inequalities between bounded self-adjoint operators are in the quadratic-form order: $S\le S'$ means $\langle x,Sx\rangle\le\langle x,S'x\rangle$ for every vector $x$, and $S\ge0$ means $S$ is positive in this sense. Square roots such as $W^{1/2}$ and $Y^{-1/2}$ are the positive square roots. The answer is **yes if and only if** both of the following operator inequalities hold on $H$:

$$W:=Y-T^*T\ \ge0,\qquad P(c):=I-Y-2cX+c^2Y\ \le r^2Y.$$

The real and imaginary parts need not commute. Equivalently, for $a=c-r$, $b=c+r$, the tests are positivity of $\left(\begin{smallmatrix}Y&X\\ X&I-Y\end{smallmatrix}\right)$ and $(1-ab)Y+(a+b)X-I\ge0$. These conditions concern **one resolvent at $i$**, not the compression of $A$ itself or a prescribed resolvent on a whole set of spectral parameters.

For every feasible interval the least possible dimension of the auxiliary space $\mathcal K\ominus VH$ is exactly

$$\dim\overline{\operatorname{ran} W^{1/2}}.$$

This is a Hilbert-space dimension; the formula does not subtract two infinite cardinals. In finite dimension the minimum ambient dimension is $\dim H+\operatorname{rank}W$, equivalently the rank of the displayed block. No auxiliary space is needed exactly when the interval tests hold and $W=0$.

A realization for **some bounded interval** exists exactly when $W\ge0$ and $Y\ge\epsilon I$ for some $\epsilon>0$. For such data the least spectral radius about any prescribed real $c$ (the minimum of $\|A-cI\|$ over realizations) is

$$r_*(c)=\big\|Y^{-1/2}P(c)Y^{-1/2}\big\|^{1/2}.$$

It is attained on a space of the minimum auxiliary dimension. There is exactly one optimal center $c_*$ for the shortest enclosing interval, and $r_*(c)^2\ge r_*(c_*)^2+(c-c_*)^2$. Uniqueness here is of the center, not of the realizing operator.

## Depends on

- [Adjoint of a bounded operator between Hilbert spaces](../adjoints-projections-and-block-operators/hilbert-adjoint-operator.md)
- [Positive operator on a real or complex inner product space](../positive-operator-hilbert.md)
- [Positive elements are the squares of positive elements](../../../operator-algebras/banach-algebras-and-functional-calculus/powers-and-square-roots-of-positive-operators/nonneg-iff-exists-nonneg-and-eq-mul-self.md)
- [Spectrum bounds over all vectors](../../spectral-theory/spectrum-of-self-adjoint-operators/self-adjoint-spectrum-subset-icc.md)

## Proof depends on

- [Ordered first resolvent identity](../../../operator-algebras/banach-algebras-and-functional-calculus/riesz-integral/resolvent-mul-resolvent.md)
- [Douglas' lemma: majorization gives a norm-bounded factor](exists-factorization-of-majorization.md)
- [Closed subspaces as ranges of orthogonal projections](../../../hilbert-spaces/hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)

## Expansion

A good expansion links:

- a definition page for the Hilbert dimension of a Hilbert space (the cardinality of an orthonormal basis);
- [The norm of a self-adjoint element of a unital C*-algebra equals its spectral radius](../../../operator-algebras/banach-algebras-and-functional-calculus/spectra-of-elements-in-c-algebras/cstar-hermitian-norm-spectral-radius.md), giving $\sigma(A)\subset[c-r,c+r]$ exactly when $\|A-cI\|\le r$;
- [Numerical radius of a self-adjoint operator](../../spectral-theory/numerical-range-and-numerical-radius/numerical-radius-eq-norm-of-is-self-adjo.md);
- a linear map of norm at most $1$ on a subspace of a Hilbert space extends uniquely to a contraction on its closure;
- a linear isometry from one Hilbert space into another does not increase Hilbert dimension;
- a bounded operator that is bounded below and has dense range is invertible;
- the polarization identity: two bounded operators on a complex Hilbert space with the same quadratic form are equal.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=97), §2.4, (2.84), printed p. 85, for the resolvent notation $(A-z)^{-1}$ used there with the first resolvent identity, here at $z=i$; §3.1, (3.42)–(3.43), printed p. 107, for the Borel transform $\langle\psi,(A-z)^{-1}\psi\rangle$ of a spectral measure and its imaginary part, whose operator forms at $z=i$ after compression are $T$ and $Y$. The main result is derived here.
