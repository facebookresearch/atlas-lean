# The least positive perturbation on a fixed subspace that destroys invertibility

Let $A$ be self-adjoint on a separable complex Hilbert space $H$, and let $\lambda\in\mathbb R$ belong to its resolvent set. Fix a nonzero closed subspace $M$, its inclusion $J:M\to H$ and its orthogonal projection $P=JJ^*$. The admissible perturbations are bounded positive operators $V$ on $H$ supported on $M$, meaning $V=PVP$; the perturbed operator $A+V$ has domain $D(A)$, and the cost of $V$ is its operator norm on $H$. Form the compression on $M$,

$$
 R=(A-\lambda I)^{-1},\qquad K=J^*RJ,\qquad \kappa=\max\{0,-\min\sigma(K)\}.
$$

Here $K$ is a bounded self-adjoint operator on $M$, so $\sigma(K)$ is a nonempty compact subset of $\mathbb R$ and has a least element.

If $\kappa=0$, then $\lambda$ stays in the resolvent set of $A+V$ for **every** admissible $V$. If $\kappa>0$, the least operator norm for which $\lambda\in\sigma(A+V)$ is $t_*=1/\kappa$. It is attained by $V=t_*P$.

When $\kappa>0$, the infimum of the costs to make $\lambda$ an **eigenvalue** is also $t_*$, even if only positive rank-one perturbations supported on $M$ are allowed. A perturbation of norm exactly $t_*$ can make $\lambda$ an eigenvalue if and only if $-\kappa$ is an eigenvalue of $K$; in that case a rank-one perturbation attains it. Thus the minimum cost for spectral inclusion need not be a minimum cost for eigenvalue inclusion. The sign constraint uses the lower edge of $K$, not its largest absolute spectral value.

## Depends on

- [Closed subspaces as ranges of orthogonal projections](../../../hilbert-spaces/hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md)
- [The inverse of an injective self-adjoint operator is self-adjoint](../../symmetric-and-closed-unbounded-operators/inverse-of-an-injective-self-adjoint-operator.md)
- [Bounded linear operator between normed spaces, and its operator norm](../operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Spectrum and eigenvalues of a closed operator](../../eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md)
- [Positive operator on a real or complex inner product space](../positive-operator-hilbert.md)
- [Adjoint of a bounded operator between Hilbert spaces](../adjoints-projections-and-block-operators/hilbert-adjoint-operator.md)

## Proof depends on

- [Positive elements are the squares of positive elements](../../../operator-algebras/banach-algebras-and-functional-calculus/powers-and-square-roots-of-positive-operators/nonneg-iff-exists-nonneg-and-eq-mul-self.md)
- [Positivity iff spectrum nonnegative](../../spectral-theory/spectrum-of-self-adjoint-operators/positive-iff-spectrum-nonneg.md)
- [Spectrum bounds over nonzero vectors](../../spectral-theory/spectrum-of-self-adjoint-operators/self-adjoint-spectrum-subset-icc-nonzero.md)
- [Orthogonal projection onto the line of a unit vector](../../../hilbert-spaces/hilbert-projection-theorem/orthogonal-projection-onto-a-unit-vector-line.md)
- [Spectrum of a multiplication operator on L²](../../integral-and-multiplication/multiplication-operators-on-l/spectrum-lp-mul-clm.md)
- [Eigenvalues of a multiplication operator on $L^2$](../../integral-and-multiplication/multiplication-operators-on-l/has-eigenvalue-lp-mul-clm-iff.md)

## Expansion

A good expansion links these prerequisites, which have no page yet:

- The resolvent factorization $A+V-\lambda I=(I+VR)(A-\lambda I)$ on $D(A)$ for bounded $V$, and the resulting test: $\lambda\in\rho(A+V)$ if and only if $I+VR$ is invertible, with matching kernels.
- For bounded $X:M\to H$ and $Y:H\to M$, $I_H+XY$ and $I_M+YX$ are invertible together and have nonzero kernels together.
- A bounded self-adjoint operator $S$ with $\langle y,Sy\rangle\ge\delta\|y\|^2$ for some $\delta>0$ is invertible.

## Sources

- The main result is derived here.
