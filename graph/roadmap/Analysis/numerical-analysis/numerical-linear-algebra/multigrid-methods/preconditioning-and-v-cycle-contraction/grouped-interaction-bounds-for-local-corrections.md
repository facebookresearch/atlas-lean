# Sharp bounds for local corrections with grouped interactions

Let $I$ be a nonempty finite set with a partition $\mathcal G$ into nonempty groups. For each $G\in\mathcal G$, let $M_G=(m_{ij})_{i,j\in G}$ be a real symmetric matrix with nonnegative entries. Write $\rho(M_G)$ for the largest absolute value of its eigenvalues.

Let $V$ and the spaces $X_i$ for $i\in I$ be finite-dimensional real inner product spaces. For each $i$ let $R_i:X_i\to V$ be linear with adjoint $R_i^*$. Use the norms induced by the respective inner products. Suppose that for every $G\in\mathcal G$, all $i,j\in G$ and all $x\in X_i$, $y\in X_j$,

$$
|\langle R_i x,R_j y\rangle_V|\le m_{ij}\|x\|\,\|y\|.
$$

No bound is required between different groups. The sum of local corrections $T=\sum_{i\in I} R_iR_i^*$ satisfies

$$
\langle Tu,u\rangle_V\le \left(\sum_{G\in\mathcal G}\rho(M_G)\right)\|u\|^2
\qquad (u\in V).
$$

If each $M_G$ is also positive semidefinite, meaning $v^\top M_G v\ge 0$ for all $v\in\mathbb R^G$, the bound is sharp for these prescribed matrices. With $d=\max_{G\in\mathcal G}|G|$, there are maps satisfying the hypotheses with $X_i=\mathbb R$ and $V=\mathbb R^d$ in the Euclidean norms for which equality holds at a unit vector.

## Depends on

- [Finite-dimensional vector space](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Positive-definite real or complex inner product](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/complex-inner-product-and-its-induced-norm.md)
- [Adjoint of a bounded operator between Hilbert spaces](../../../../operator-theory/bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md)
- [Eigenvalues of a linear map](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md)

## Proof depends on

- [Inner product on a finite ℓ² product of inner product spaces](../../../../hilbert-spaces/hilbert-direct-sum-finite.md)
- [Adjoint preserves the operator norm](../../../../operator-theory/bounded-operators/douglas-factorization-lemma/norm-adjoint.md)
- [Eigenbasis expansion of the quadratic form of a self-adjoint operator](../../../../operator-theory/eigenvalue-inequalities/courant-fischer-min-max-theorem/inner-self-apply-eq-expansion.md)
- [Rank-constrained Gram-matrix realization](../../../../convex-analysis-and-variations/optimization-algorithms/performance-estimation-and-verifiable-modeling/performance-estimation-semidefinite-framework/rank-constrained-gram-matrix-realization.md)

## Expansion

Simultaneous attainment of the extremal quadratic values for prescribed positive semidefinite Gram matrices.

## Sources

- Mathlib, [adjoints](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L108-L116) and [positive semidefinite matrices](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/PosDef.lean#L60-L63), for definitions only. The grouped bound and its sharpness are derived here.
