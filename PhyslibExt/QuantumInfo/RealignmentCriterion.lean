/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
The proof of `traceNorm_eq_sum_sqrt_eigenvalues` adapts the square-matrix proof in
`QuantumInfo/ForMathlib/MatrixNorm/TraceNorm.lean` (Physlib).
Copyright (c) 2025 Alex Meiburg.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Alex Meiburg
-/

module

public import QuantumInfo.States.Mixed.MState
public import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm
public import Mathlib.Analysis.InnerProductSpace.SingularValues

/-!
# Realignment of separable bipartite states

The sum of the singular values of a separable state's realigned matrix is at most one.

## i. Overview

Realignment turns a Kronecker product of two local density matrices into a rank-one outer
product of their vectorized entries. Each vector has Euclidean norm at most one; convexity of
the trace norm then gives the criterion for a finite ensemble of product states.

## ii. Key results

* `Realignment.realign`: Chen and Wu's regrouping of the four matrix indices.
* `Realignment.rect_traceNorm_eq_sum_singularValues`: trace norm as a sum of singular values.
* `Realignment.traceNorm_realign_le_one`: the realignment criterion for separable states.

## iii. Table of contents

* §A: the realignment map.
* §B: rectangular trace norms and singular values.
* §C: density matrices and the separability criterion.

## iv. References

* K. Chen and L.-A. Wu, *A matrix realignment method for recognizing entanglement*,
Quantum Information and Computation 3 (2003), no. 3, 193–202
([DOI](https://doi.org/10.26421/QIC3.3-1)), read in
  [arXiv:quant-ph/0205017v5, §2, pp. 3–4](https://arxiv.org/pdf/quant-ph/0205017v5#page=3).
-/

namespace Realignment

open Matrix Finset
open scoped Matrix Kronecker ComplexConjugate

/-! ## A. The realignment map -/

/-- **Realignment of a bipartite matrix.**

For a matrix $Z$ on two subsystems of dimensions $m,n$, the $m^2$-by-$n^2$ matrix $R(Z)$ has
entry $R(Z)_{(i,j),(k,l)}=Z_{(i,k),(j,l)}$. The pair $(i,j)$ labels a block and $(k,l)$ an
entry of that block. In the source's column-stacking convention $i$ varies fastest in $(i,j)$
and $k$ varies fastest in $(k,l)$. No entry is conjugated.

Source: K. Chen and L.-A. Wu, *A matrix realignment method for recognizing entanglement*,
Quantum Information and Computation 3 (2003), no. 3, 193–202
([DOI](https://doi.org/10.26421/QIC3.3-1)), read in
[arXiv:quant-ph/0205017v5, §2, Eq. (2), p. 3](https://arxiv.org/pdf/quant-ph/0205017v5#page=3).
The pair indices here retain the source's two vectorization indices without flattening them. -/
@[expose] public def realign {a b : Type*} (Z : Matrix (a × b) (a × b) ℂ) :
    Matrix (a × a) (b × b) ℂ :=
  Matrix.of fun ij kl ↦ Z (ij.1, kl.1) (ij.2, kl.2)

/-! ## B. Rectangular trace norms and singular values -/

section

variable {m n : Type*} [Fintype m] [Fintype n]

/- The triangle inequality for the trace norm of rectangular complex matrices. -/
private theorem rect_triangle (A B : Matrix m n ℂ) :
    (A + B).traceNorm ≤ A.traceNorm + B.traceNorm := by
  classical
  let I : Matrix (m ⊕ n) (m ⊕ n) ℂ := 1
  let U : Matrix (m ⊕ n) m ℂ := I.submatrix id Sum.inl
  let V : Matrix (m ⊕ n) n ℂ := I.submatrix id Sum.inr
  have hU : U.Isometry := Matrix.submatrix_one_id_right_isometry Sum.inl_injective
  have hV : V.Isometry := Matrix.submatrix_one_id_right_isometry Sum.inr_injective
  have h (X : Matrix m n ℂ) : (U * X * Vᴴ).traceNorm = X.traceNorm := by
    rw [Matrix.traceNorm_isometry_right hV, Matrix.traceNorm_isometry_left hU]
  simpa only [← Matrix.add_mul, ← Matrix.mul_add, h] using
    Matrix.traceNorm_add_le (U * A * Vᴴ) (U * B * Vᴴ)

/- The trace norm of a finite sum is at most the sum of the trace norms. -/
private theorem rect_sum_le {ι : Type*} (s : Finset ι) (A : ι → Matrix m n ℂ) :
    (∑ i ∈ s, A i).traceNorm ≤ ∑ i ∈ s, (A i).traceNorm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (rect_triangle _ _).trans (add_le_add_right ih _)

end

section

variable {m n : Type*} [Fintype m] [Fintype n]

private lemma exists_isometry_replicateCol {u : m → ℂ} (hu : u ≠ 0) :
    ∃ U : Matrix m Unit ℂ, U.Isometry ∧
      replicateCol Unit u = (Real.sqrt (∑ i, ‖u i‖ ^ 2) : ℂ) • U := by
  let x : EuclideanSpace ℂ m := WithLp.toLp 2 u
  have hx : x ≠ 0 := fun h ↦ hu (congrArg WithLp.ofLp h)
  let y : EuclideanSpace ℂ m := (‖x‖ : ℂ)⁻¹ • x
  have hy : ‖y‖ = 1 := norm_smul_inv_norm hx
  refine ⟨replicateCol Unit y.ofLp, ?_, ?_⟩
  · change (replicateCol Unit y.ofLp)ᴴ * replicateCol Unit y.ofLp = 1
    ext i j
    rw [conjTranspose_replicateCol, replicateRow_mul_replicateCol_apply, dotProduct_comm,
      ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K, hy]
    simp
  · change replicateCol Unit x.ofLp = (Real.sqrt (∑ i, ‖x i‖ ^ 2) : ℂ) • _
    rw [← EuclideanSpace.norm_eq]
    ext i j
    change x i = (‖x‖ : ℂ) * ((‖x‖ : ℂ)⁻¹ * x i)
    simp [hx]

/- The trace norm of the unconjugated outer product is the product of the two Euclidean lengths. -/
private theorem traceNorm_vecMulVec (u : m → ℂ) (v : n → ℂ) :
    (Matrix.vecMulVec u v).traceNorm =
      Real.sqrt (∑ i, ‖u i‖ ^ 2) * Real.sqrt (∑ j, ‖v j‖ ^ 2) := by
  classical
  obtain rfl | hu := eq_or_ne u 0
  · simp [vecMulVec_eq Unit]
  obtain rfl | hv := eq_or_ne v 0
  · simp [vecMulVec_eq Unit]
  obtain ⟨U, hU, hcol⟩ := exists_isometry_replicateCol hu
  obtain ⟨V, hV, hcol'⟩ := exists_isometry_replicateCol (u := star v) (by simpa using hv)
  have hrow : replicateRow Unit v = (Real.sqrt (∑ j, ‖v j‖ ^ 2) : ℂ) • Vᴴ := by
    simpa [Pi.star_apply] using congrArg Matrix.conjTranspose hcol'
  have hunit : (U * Vᴴ).traceNorm = 1 := by
    let _ : DecidableEq Unit := Classical.decEq Unit
    have hV' : V.Isometry := by convert! hV
    have hU' : Uᴴ * U = 1 := by change U.Isometry; convert! hU
    rw [traceNorm_isometry_right hV']
    simp [traceNorm, hU', Matrix.trace]
  rw [vecMulVec_eq Unit, hcol, hrow, Matrix.smul_mul, Matrix.mul_smul,
    traceNorm_smul, traceNorm_smul, hunit]
  simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]

end

section

open scoped ComplexOrder MatrixOrder

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/- The trace norm of a rectangular matrix is the sum of the square roots of the
Gram matrix's eigenvalues, with multiplicity. -/
private theorem traceNorm_eq_sum_sqrt_eigenvalues (A : Matrix m n ℂ) :
    A.traceNorm = ∑ i, Real.sqrt ((isHermitian_conjTranspose_mul_self A).eigenvalues i) := by
  have h := isHermitian_conjTranspose_mul_self A
  rw [Matrix.traceNorm, CFC.sqrt_eq_real_sqrt _ (posSemidef_conjTranspose_mul_self A).nonneg,
    cfcₙ_eq_cfc, h.cfc_eq, Matrix.IsHermitian.cfc]
  simp [Matrix.trace_mul_comm, Matrix.mul_assoc]

/-- **Trace norm as a sum of singular values for rectangular matrices.**

For a complex matrix $A$ with $N$ columns, $\operatorname{tr}\sqrt{A^*A}$ equals the sum of
the first $N$ singular values of its Euclidean linear map, with multiplicity (including zeros).
This identifies the existing matrix trace norm with Mathlib's linear-map singular values.

Derived here from the spectral theorem for $A^*A$. The convention for singular values is that of
K. Chen and L.-A. Wu, *A matrix realignment method for recognizing entanglement*,
Quantum Information and Computation 3 (2003), no. 3, 193–202
([DOI](https://doi.org/10.26421/QIC3.3-1)), read in
[arXiv:quant-ph/0205017v5, §2, Eq. (3), p. 3](https://arxiv.org/pdf/quant-ph/0205017v5#page=3). -/
public theorem rect_traceNorm_eq_sum_singularValues (A : Matrix m n ℂ) :
    A.traceNorm = ∑ i ∈ Finset.range (Fintype.card n), A.toEuclideanLin.singularValues i := by
  classical
  let h := isHermitian_conjTranspose_mul_self A
  let T := A.toEuclideanLin
  have gram : (Aᴴ * A).toEuclideanLin = T.adjoint ∘ₗ T :=
    (toLpLin_mul_same 2 Aᴴ A).trans (congrArg (fun S ↦ S ∘ₗ T)
      (toEuclideanLin_conjTranspose_eq_adjoint A))
  have eig_congr {S U : Module.End ℂ (EuclideanSpace ℂ n)} (he : S = U)
      (hS : S.IsSymmetric) (hU : U.IsSymmetric) :
      hS.eigenvalues finrank_euclideanSpace = hU.eigenvalues finrank_euclideanSpace := by
    subst U
    rfl
  have eig : h.eigenvalues₀ = T.isSymmetric_adjoint_comp_self.eigenvalues finrank_euclideanSpace :=
    eig_congr gram _ _
  let e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin _)
  calc
    A.traceNorm = ∑ i, Real.sqrt (h.eigenvalues i) := traceNorm_eq_sum_sqrt_eigenvalues A
    _ = ∑ j : Fin (Fintype.card n), T.singularValues (j : ℕ) := by
      refine Fintype.sum_equiv e.symm _ _ fun i ↦ ?_
      change Real.sqrt (h.eigenvalues₀ (e.symm i)) = T.singularValues (e.symm i : ℕ)
      rw [eig, T.singularValues_fin finrank_euclideanSpace]
    _ = _ := Fin.sum_univ_eq_sum_range (fun j ↦ T.singularValues j) _

end

/-! ## C. Density matrices and the separability criterion -/

section

variable {d a b : Type*} [Fintype d] [DecidableEq d]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/- The squared Euclidean norm of the vector of matrix entries is the state's purity. -/
private lemma density_sum_sq_eq_purity (ρ : MState d) :
    (∑ ij : d × d, ‖ρ.m ij.1 ij.2‖ ^ 2) = (ρ.purity : ℝ) := by
  change _ = (ρ.m * ρ.m).trace.re
  simp only [Fintype.sum_prod_type, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← ρ.Hermitian.apply j i]
  change _ = (ρ.m i j * conj (ρ.m i j)).re
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/- The vector of entries of a density matrix has Euclidean norm at most one. -/
private lemma density_vec_norm_le_one (ρ : MState d) :
    Real.sqrt (∑ ij : d × d, ‖ρ.m ij.1 ij.2‖ ^ 2) ≤ 1 := by
  rw [density_sum_sq_eq_purity]
  calc
    _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt ρ.purity.property.2
    _ = 1 := Real.sqrt_one

/- A separable mixed state is a finite convex combination of Kronecker products,
expressed on underlying complex matrices. -/
private lemma exists_fin_decomposition_of_isSeparable (ρ : MState (a × b)) (h : ρ.IsSeparable) :
    ∃ (k : ℕ) (p : Fin k → ℝ) (A : Fin k → MState a) (B : Fin k → MState b),
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
        ρ.m = ∑ i, (p i : ℂ) • (A i).m.kronecker (B i).m := by
  classical
  obtain ⟨s, q, hρ⟩ := h
  let e := (Fintype.equivFin ↥s).symm
  refine ⟨_, fun i ↦ (q (e i) : ℝ), fun i ↦ (e i).val.1, fun i ↦ (e i).val.2,
    fun i ↦ (q (e i)).property.1, (e.sum_comp _).trans q.normalized, ?_⟩
  have hm := congrArg HermitianMat.mat hρ
  simp only [HermitianMat.mat_finset_sum, HermitianMat.mat_smul, HermitianMat.kronecker_mat,
    MState.mat_M] at hm
  rw [hm]
  exact (e.sum_comp (fun x ↦ (q x : ℂ) • x.val.1.m.kronecker x.val.2.m)).symm

end

variable {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]

private lemma realign_ensemble {κ : Type*} [Fintype κ] (p : κ → ℝ)
    (A : κ → MState a) (B : κ → MState b) :
    realign (∑ i, (p i : ℂ) • ((A i).m.kronecker (B i).m)) =
      ∑ i, (p i : ℂ) • Matrix.vecMulVec (fun x : a × a ↦ (A i).m x.1 x.2)
        (fun y : b × b ↦ (B i).m y.1 y.2) := by
  ext x y
  simp [realign, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply]

/-- **Trace-norm realignment criterion for separable bipartite density matrices.**

Let $\rho$ be a density matrix on a finite complex bipartite system. Suppose it is separable:
$\rho=\sum_i p_i A_i\otimes B_i$ for a finite family of positive semidefinite, trace-one
local matrices, with $p_i\ge0$ and $\sum_i p_i=1$. Regroup the indices by
$R(\rho)_{(i,j),(k,l)}=\rho_{(i,k),(j,l)}$. Then $\|R(\rho)\|_{\mathrm{tr}}\le 1$, where the
trace norm is the sum of singular values. Thus a value strictly above one certifies entanglement;
the converse is not asserted.

Source: K. Chen and L.-A. Wu, *A matrix realignment method for recognizing entanglement*,
Quantum Information and Computation 3 (2003), no. 3, 193–202
([DOI](https://doi.org/10.26421/QIC3.3-1)), read in
[arXiv:quant-ph/0205017v5, main theorem, pp. 3–4](https://arxiv.org/pdf/quant-ph/0205017v5#page=3).
The proof in the source refines to pure product factors. Here the vectorized norm of
each possibly mixed local factor equals the square root of its purity and is at most one. -/
public theorem traceNorm_realign_le_one (ρ : MState (a × b)) (h : ρ.IsSeparable) :
    (realign ρ.m).traceNorm ≤ 1 := by
  obtain ⟨k, p, A, B, hp, ht, hρ⟩ := exists_fin_decomposition_of_isSeparable ρ h
  rw [hρ, realign_ensemble p A B]
  refine (rect_sum_le univ _).trans (ht ▸ sum_le_sum fun i _ ↦ ?_)
  rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp i),
    traceNorm_vecMulVec]
  apply mul_le_of_le_one_right (hp i)
  exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) (density_vec_norm_le_one (A i))).trans
    (density_vec_norm_le_one (B i))

end Realignment
