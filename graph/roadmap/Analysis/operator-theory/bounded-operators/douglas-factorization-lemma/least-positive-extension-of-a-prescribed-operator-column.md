# Least positive extension of a prescribed operator column

Let $M$ be a closed subspace of a complex Hilbert space $H$, $J:M\to H$ its inclusion, and $T:M\to H$ bounded. The prescribed column is the **entire** action $AJ=T$, not merely the compression $J^*AJ=B$, where $B=J^*T$. Operator inequalities are in quadratic-form order, and “positive” includes zero.

A bounded positive $A:H\to H$ with $AJ=T$ exists exactly when $B\ge0$ and $T^*T\le cB$ for some finite $c\ge0$. In that case let $R=\overline{\operatorname{ran}B^{1/2}}\subseteq M$, and define $K:R\to H$ by continuous extension of $K(B^{1/2}x)=Tx$. Then

$$
 L(T)=KK^*,\qquad \|L(T)\|=\min\{c\ge0:T^*T\le cB\}.
$$

Here $L(T)$ is the **least** positive extension in operator order and has the smallest operator norm among bounded positive extensions. All bounded positive extensions are $L(T)+J_\perp D J_\perp^*$, with $J_\perp:M^\perp\to H$ the inclusion and $D$ any bounded positive operator on $M^\perp$.

For real numbers $a<b$, a self-adjoint completion with $a I_H\le A\le b I_H$ exists exactly when

$$
 B=B^*,\qquad \left\|T-\tfrac{a+b}{2}J\right\|\le\tfrac{b-a}{2}.
$$

When these conditions hold, the solutions are precisely the whole closed order interval with endpoints $a I_H+L(T-aJ)$ and $b I_H-L(bJ-T)$, where $L(S)$ denotes the operator $L$ above built from a column $S:M\to H$ in place of $T$. No inverse of $B$, or of either shifted compression, is required. For $a=b$ the only possibility is $T=aJ$ and $A=a I_H$.

## Depends on

- [Bounded linear operator between normed spaces, and its operator norm](../operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md): all norms here are operator norms, with $M$ carrying the inherited Hilbert norm.
- [Positive operator on a real or complex inner product space](../positive-operator-hilbert.md): positivity of $A$, $B$ and $D$, and the quadratic-form order, in which $X\le Y$ means that $Y-X$ is positive.
- [Adjoint of a bounded operator between Hilbert spaces](../adjoints-projections-and-block-operators/hilbert-adjoint-operator.md): the adjoints $J^*$, $T^*$, $K^*$ and $J_\perp^*$, with inner products linear in the second variable.
- [Orthogonal complement in a Hilbert space](../../../hilbert-spaces/hilbert-projection-theorem/orthogonal-complement.md): the subspace $M^\perp$.
- [Unique bounded extension of a bounded linear map from a dense subspace](../operator-norms-open-mapping-uniform-boundedness/bounded-extension-and-operator-convergence/bounded-extension-from-a-dense-subspace.md): the continuous extension that defines $K$.
- [Positive square roots are unique](../../../operator-algebras/banach-algebras-and-functional-calculus/powers-and-square-roots-of-positive-operators/mul-self-eq-mul-self-iff.md): $B^{1/2}$ denotes the positive square root of $B$.

## Proof depends on

- [Positive elements are the squares of positive elements](../../../operator-algebras/banach-algebras-and-functional-calculus/powers-and-square-roots-of-positive-operators/nonneg-iff-exists-nonneg-and-eq-mul-self.md)
- [Douglas' lemma: majorization gives a norm-bounded factor](exists-factorization-of-majorization.md)
- [Adjoint preserves the operator norm](norm-adjoint.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)

## Expansion

A good expansion links:

- the identity $K^*J=B^{1/2}$, which makes $KK^*$ a positive extension of $T$ (no page yet);
- the factorization $K=A^{1/2}W$, with $W:R\to H$ an isometry, for every bounded positive extension $A$ of $T$, which gives $KK^*\le A$ (no page yet);
- the description of a self-adjoint $A$ with $aI_H\le A\le bI_H$ as one with $\|A-\frac{a+b}2I_H\|\le\frac{b-a}2$ (no page yet);
- [Douglas' lemma: majorization gives a norm-bounded factor](exists-factorization-of-majorization.md);
- [Numerical radius of a self-adjoint operator](../../spectral-theory/numerical-range-and-numerical-radius/numerical-radius-eq-norm-of-is-self-adjo.md);
- [Positive elements are the squares of positive elements](../../../operator-algebras/banach-algebras-and-functional-calculus/powers-and-square-roots-of-positive-operators/nonneg-iff-exists-nonneg-and-eq-mul-self.md);
- [Adjoint preserves the operator norm](norm-adjoint.md).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=150), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §4.3, (4.30)–(4.33), printed pp. 138–139, for the positive square root as it enters the absolute value $|A|=\sqrt{A^*A}$ of a bounded operator; $B^{1/2}$ follows that convention. The main result is derived here.
