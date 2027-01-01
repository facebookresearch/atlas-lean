# Elliptical potential bound for positive semidefinite increments

Let $d\ge1$ and $\lambda>0$, let $X_1,\dots,X_T$ be real symmetric positive semidefinite $d\times d$ matrices with $\operatorname{tr}X_t\le1$, and let $M_t=\lambda I+\sum_{s\le t}X_s$ for $0\le t\le T$. Then

$$
\sum_{t=1}^T\operatorname{tr}\bigl(X_tM_{t-1}^{-1}\bigr)\le\Bigl(1+\frac1\lambda\Bigr)\log\frac{\det M_T}{\det M_0}\le\Bigl(1+\frac1\lambda\Bigr)d\log\Bigl(1+\frac T{d\lambda}\Bigr).
$$

For matrices $X_t=a_ta_t^{\mathsf T}$ of rank one, with each term of the sum capped at $1$, see the [elliptical potential lemma](../../multi-armed-bandits/linear-bandits/elliptical-potential-lemma.md).

## Depends on

None.

## Proof depends on

- Positivity: $\lambda I$ is positive definite and each $X_s$ positive semidefinite, so every $M_t$ is positive definite and $\det M_t>0$ (Mathlib, `Matrix.PosDef.one`, `Matrix.PosDef.smul`, `Matrix.posSemidef_sum`, `Matrix.PosDef.add_posSemidef`, `Matrix.PosDef.det_pos`).
- [Positive-definite matrices are congruent to the identity](../../../../../../LinearAlgebra/bilinear-and-quadratic-forms/simultaneous-diagonalization-by-congruence/exists-is-unit-transpose-mul-mul-eq-one.md), for an invertible $Q$ with $Q^{\mathsf T}M_{t-1}Q=I$; then $M_{t-1}(QQ^{\mathsf T})=I$, so $M_{t-1}^{-1}=QQ^{\mathsf T}$ (Mathlib, `Matrix.inv_eq_right_inv`).
- Congruence preserves positive semidefiniteness, so $A=Q^{\mathsf T}X_tQ$ is symmetric positive semidefinite, with nonnegative eigenvalues (Mathlib, `Matrix.PosSemidef.conjTranspose_mul_mul_same`, `Matrix.conjTranspose_eq_transpose_of_trivial`, `Matrix.PosSemidef.eigenvalues_nonneg`); matrix products are associative and distribute over sums, so $Q^{\mathsf T}(M_{t-1}+X_t)Q=I+A$ (Mathlib, `Matrix.mul_assoc`, `Matrix.mul_add`, `Matrix.add_mul`).
- [Spectral theorem for Hermitian matrices](../../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/spectral-theorem-for-hermitian-matrices.md), for the real eigenvalues and orthonormal eigenvectors of the symmetric matrices $A$ and $X_t$. In an orthonormal eigenbasis of $A$ with eigenvalues $\mu_i$, the matrix $I+A$ is diagonal with entries $1+\mu_i$, so $\det(I+A)=\prod_i(1+\mu_i)$ (Mathlib, `Matrix.det_diagonal`); and in an orthonormal eigenbasis of $X_t$, with eigenvalues $\nu_j\ge0$ and coordinates $w_j$ of $y$, $y^{\mathsf T}X_ty=\sum_j\nu_j w_j^2\le\lambda_{\max}(X_t)\|y\|^2$, the change to an orthonormal basis preserving norms.
- [Trace dominates each eigenvalue of a positive-semidefinite matrix](../../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-spectral-norm-of-hermitian-matri/largest-and-smallest-eigenvalues/eigenvalues-le-re-trace.md): $\lambda_{\max}(X_t)\le\operatorname{tr}X_t\le1$.
- [Trace of a product in either order](../../../../../../LinearAlgebra/linear-maps-and-duality/trace-of-a-linear-map/trace-mul-comm.md), for $\operatorname{tr}(X_tQQ^{\mathsf T})=\operatorname{tr}(Q^{\mathsf T}X_tQ)$.
- [AM–GM inequality for real positive semidefinite matrices over an arbitrary finite index type](../../../../../../LinearAlgebra/positive-definite-matrices/determinant-inequalities/hadamard-s-inequality-and-determinant-bounds-for/det-le-pow-trace-div-card.md), for $\det M_T\le(\operatorname{tr}M_T/d)^d$.
- [Linear lower bound for the exponential](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/add-one-le-exp.md), for $\log(1+x)\ge x/(1+x)$ when $x\ge0$, with [the logarithm of a reciprocal](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log-inv.md) and the monotonicity of the logarithm on positive reals, $\log\exp z=z$, and $\log(1+x)\ge0$ before replacing $1+x$ by $1+1/\lambda$ (Mathlib, `Real.log_le_log`, `Real.log_exp`, `Real.log_nonneg`).
- The determinant is multiplicative and invariant under transposition, a symmetric matrix has determinant and trace equal to the product and the sum of its eigenvalues, and the trace is linear with $\operatorname{tr}I=d$ and $\det(\lambda I)=\lambda^d$ (Mathlib, `Matrix.det_mul`, `Matrix.det_transpose`, `Matrix.IsHermitian.det_eq_prod_eigenvalues`, `Matrix.IsHermitian.trace_eq_sum_eigenvalues`, `Matrix.trace_add`, `Matrix.trace_sum`, `Matrix.trace_smul`, `Matrix.trace_one`, `Matrix.det_smul`, `Matrix.det_one`).
- [Real logarithm of a finite product](../../../../../../Economics/asset-pricing-and-financial-risk/part-01/asset-and-portfolio-returns/total-log-return-eq-sum.md), [real logarithm of a quotient](../../../../../../Physics/quantities-and-measurement/quantity-calculus-and-dimensionless-groups/log-ratio-eq-log-sub-log.md) and [logarithm of a natural-number power](../../../../../../Biology/bioinformatics/statistical-models-of-genomic-data/allelic-imbalance-overdispersion/log-unaligned-penalty.md), the last after AM–GM; a telescoping sum collapses (Mathlib, `Finset.sum_range_sub`).

## Expansion

- Formalize the statement.

## Sources

- A. Agarwal, S. Kakade, A. Krishnamurthy and W. Sun, "FLAMBE: Structural Complexity and Representation Learning of Low Rank MDPs", Advances in Neural Information Processing Systems 33 (NeurIPS 2020), numbers from arXiv:2006.10814v2, <https://arxiv.org/abs/2006.10814v2>, Appendix F, Lemma 26 and its proof, there with $\log(1+T/d)$, which agrees with the bound here for $\lambda=1$. The form given here and its proof are derived here.
