/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Matrix.Order
public import MathlibExt.Analysis.InnerProductSpace.EckartYoungFrobenius
public import MathlibExt.LinearAlgebra.Matrix.DoubleCentering
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Generalized matrix decomposition and the GMD biplot

`IsGMDSolution` is the constrained least-squares problem of Wang, Randolph, Shojaie and Ma,
*The generalized matrix decomposition biplot and its application to microbiome data*, mSystems 4
(2019), e00504-19, Equation 3 (doi:10.1128/mSystems.00504-19). Its objective is the squared
Frobenius norm after multiplication by the two positive semidefinite square roots. A minimizer
exists whenever both kernels have rank at least the requested number of components.

Wang et al. attribute the decomposition and the proof of Proposition 1 to Y. Escoufier,
*Operator related to a data matrix: a survey*, COMPSTAT 2006, pp. 285–297. G. I. Allen,
L. Grosenick and J. Taylor, *A generalized least-square matrix decomposition*, J. Amer. Statist.
Assoc. 109 (2014), 145–159 (doi:10.1080/01621459.2013.852978), develop the square-root SVD
construction and its optimality.

For positive definite kernels every minimizer obeys both equations of Proposition 1. For
singular kernels the equations hold modulo the kernels; a suitable representative satisfies the
unweighted equations up to the rank of the transformed data, but other minimizers need not.
-/

public section

namespace Matrix.GeneralizedMatrixDecomposition

open EckartYoungFrobenius
open scoped MatrixOrder

variable {n p q : ℕ}
variable {H : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin p) (Fin p) ℝ}
variable {X : Matrix (Fin n) (Fin p) ℝ}
variable {U : Matrix (Fin n) (Fin q) ℝ} {V : Matrix (Fin p) (Fin q) ℝ} {S : Fin q → ℝ}

/-- For a real data matrix `X` and square real kernels `H,R`, the criterion is `tr(X R Xᵀ H)`.
For positive semidefinite kernels it is the square of a seminorm; singular kernels can give
zero energy to a nonzero matrix. -/
@[expose]
noncomputable def weightedFrobSq (H : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) : ℝ := (X * R * Xᵀ * H).trace

private theorem sqrt_transpose (B : Matrix (Fin n) (Fin n) ℝ) : (CFC.sqrt B)ᵀ = CFC.sqrt B :=
  (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.isSymm

private theorem trace_gram (Y : Matrix (Fin n) (Fin p) ℝ) : (Y * Yᵀ).trace = frobSq Y := by
  simp [trace, diag, Matrix.mul_apply, frobSq, pow_two]

/-- If `H,R` are positive semidefinite, `tr(X R Xᵀ H) = ‖√H X √R‖²_F`, where the right
side is the sum of the squared entries. Neither kernel needs to be invertible. -/
theorem weightedFrobSq_eq_frobSq_sqrt (hH : H.PosSemidef) (hR : R.PosSemidef)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    weightedFrobSq H R X = frobSq (CFC.sqrt H * X * CFC.sqrt R) := by
  rw [← trace_gram, transpose_mul, transpose_mul, sqrt_transpose, sqrt_transpose]
  have h1 := CFC.sqrt_mul_sqrt_self H hH.nonneg
  have h2 := CFC.sqrt_mul_sqrt_self R hR.nonneg
  calc
    _ = ((X * (CFC.sqrt R * CFC.sqrt R) * Xᵀ * CFC.sqrt H) * CFC.sqrt H).trace := by
      rw [h2, mul_assoc _ (CFC.sqrt H), h1, weightedFrobSq]
    _ = _ := by rw [trace_mul_comm]; simp only [Matrix.mul_assoc]

/-- The weighted squared Frobenius criterion is nonnegative when both kernels are positive
semidefinite. -/
theorem weightedFrobSq_nonneg (hH : H.PosSemidef) (hR : R.PosSemidef)
    (X : Matrix (Fin n) (Fin p) ℝ) : 0 ≤ weightedFrobSq H R X := by
  rw [weightedFrobSq_eq_frobSq_sqrt hH hR, frobSq_eq_norm_sq]
  exact sq_nonneg _

/-- The constraints on real `q`-component factors are `Uᵀ H U = Iq`, `Vᵀ R V = Iq`,
and `Sᵢ ≥ 0` for every `i < q`, with the middle factor represented by `diag(S)`. -/
@[expose]
def IsGMDFeasible (H : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (U : Matrix (Fin n) (Fin q) ℝ) (S : Fin q → ℝ) (V : Matrix (Fin p) (Fin q) ℝ) : Prop :=
  Uᵀ * H * U = 1 ∧ Vᵀ * R * V = 1 ∧ ∀ k, 0 ≤ S k

/-- A solution of Equation 3 minimizes `tr(E R Eᵀ H)`, where `E = X − U diag(S) Vᵀ`,
among all triples of the same size satisfying `Uᵀ H U = I`, `Vᵀ R V = I` and `Sᵢ ≥ 0`
for every component. The predicate does not require the values to be sorted. -/
@[expose]
def IsGMDSolution (H : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (U : Matrix (Fin n) (Fin q) ℝ) (S : Fin q → ℝ)
    (V : Matrix (Fin p) (Fin q) ℝ) : Prop :=
  IsGMDFeasible H R U S V ∧ ∀ (U' : Matrix (Fin n) (Fin q) ℝ) (S' : Fin q → ℝ)
    (V' : Matrix (Fin p) (Fin q) ℝ), IsGMDFeasible H R U' S' V' →
      weightedFrobSq H R (X - U * diagonal S * Vᵀ) ≤
        weightedFrobSq H R (X - U' * diagonal S' * V'ᵀ)

private theorem cross_trace (X : Matrix (Fin n) (Fin p) ℝ) :
    (X * R * (U * diagonal S * Vᵀ)ᵀ * H).trace =
      ∑ k, S k * (Uᵀ * H * X * R * V) k k := by
  rw [transpose_mul, transpose_mul, diagonal_transpose, transpose_transpose]
  calc
    _ = ((X * R * V * diagonal S) * (Uᵀ * H)).trace := by simp only [Matrix.mul_assoc]
    _ = ((Uᵀ * H * X * R * V) * diagonal S).trace := by
      rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
    _ = _ := by simp [trace, diag, mul_diagonal, mul_comm]

private theorem cross_swap (hH : H.IsHermitian) (hR : R.IsHermitian)
    (X Y : Matrix (Fin n) (Fin p) ℝ) :
    (Y * R * Xᵀ * H).trace = (X * R * Yᵀ * H).trace := by
  rw [← trace_transpose (Y * R * Xᵀ * H)]
  simp only [transpose_mul, transpose_transpose, hH.isSymm.eq, hR.isSymm.eq]
  rw [trace_mul_comm H]; simp only [Matrix.mul_assoc]

private theorem gram_diagonal (hU : Uᵀ * H * U = 1) (hV : Vᵀ * R * V = 1) :
    Uᵀ * H * (U * diagonal S * Vᵀ) * R * V = diagonal S := by
  calc
    _ = (Uᵀ * H * U) * diagonal S * (Vᵀ * R * V) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU, hV, Matrix.one_mul, Matrix.mul_one]

/-- The weighted squared norm of `U diag(S) Vᵀ` is `∑ₖ Sₖ²` when the columns of `U` and
`V` are orthonormal in the two kernel metrics. No sign condition on `S` is needed. -/
theorem weightedFrobSq_reconstruction (hU : Uᵀ * H * U = 1) (hV : Vᵀ * R * V = 1) :
    weightedFrobSq H R (U * diagonal S * Vᵀ) = ∑ k, S k ^ 2 := by
  rw [weightedFrobSq, cross_trace, gram_diagonal hU hV]
  simp [pow_two]

private theorem weightedFrobSq_sub_expansion (hH : H.IsHermitian) (hR : R.IsHermitian)
    (hU : Uᵀ * H * U = 1) (hV : Vᵀ * R * V = 1) (X : Matrix (Fin n) (Fin p) ℝ) :
    weightedFrobSq H R (X - U * diagonal S * Vᵀ) = weightedFrobSq H R X -
      2 * ∑ k, S k * (Uᵀ * H * X * R * V) k k + ∑ k, S k ^ 2 := by
  let Y := U * diagonal S * Vᵀ
  have hYY : (Y * R * Yᵀ * H).trace = ∑ k, S k ^ 2 := by
    rw [cross_trace Y, gram_diagonal hU hV]
    simp [pow_two]
  change weightedFrobSq H R (X - Y) = _
  simp only [weightedFrobSq, transpose_sub, Matrix.sub_mul, Matrix.mul_sub, trace_sub]
  rw [cross_swap hH hR X Y, hYY, cross_trace X]
  ring

private theorem residual_eq_sub_component_energy_aux (hH : H.IsHermitian) (hR : R.IsHermitian)
    (hf : IsGMDFeasible H R U S V) (hd : X * R * V = U * diagonal S) :
    weightedFrobSq H R (X - U * diagonal S * Vᵀ) = weightedFrobSq H R X - ∑ k, S k ^ 2 := by
  have hdiag : Uᵀ * H * X * R * V = diagonal S := calc
    _ = (Uᵀ * H) * (X * R * V) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hd, ← Matrix.mul_assoc, hf.1, Matrix.one_mul]
  rw [weightedFrobSq_sub_expansion hH hR hf.1 hf.2.1, hdiag]
  simp only [diagonal_apply_eq, ← sq]
  ring

private theorem eigen_equation_of_duality (hL : X * R * V = U * diagonal S)
    (hR : V * diagonal S = Xᵀ * H * U) : X * R * Xᵀ * H * U = U * diagonal S ^ 2 := by
  calc
    _ = (X * R) * (Xᵀ * H * U) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [← hR, ← Matrix.mul_assoc, hL, Matrix.mul_assoc, pow_two]

/-- The two-sided transform is `A = √H X √R`. For positive semidefinite kernels these are
their positive semidefinite square roots. A kernel that is not positive semidefinite has
functional-calculus square root zero, so `A = 0` if either kernel is not positive semidefinite. -/
@[expose]
noncomputable def whiten (H : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) := CFC.sqrt H * X * CFC.sqrt R

private theorem component_pos {A : Matrix (Fin n) (Fin p) ℝ} (hq : q ≤ A.rank) (i : Fin q) :
    0 < singularSeq A i := by
  apply (toEuclideanLin A).singularValues_pos_iff_lt_finrank_range.mpr
  have hr : A.rank = Module.finrank ℝ (toEuclideanLin A).range :=
    A.rank_eq_finrank_range_toLin (EuclideanSpace.basisFun _ ℝ).toBasis
      (EuclideanSpace.basisFun _ ℝ).toBasis
  exact i.isLt.trans_le (hq.trans hr.le)

private noncomputable def rightBlock (A : Matrix (Fin n) (Fin p) ℝ) (hq : q ≤ A.rank) :
    Matrix (Fin p) (Fin q) ℝ :=
  of fun j k ↦ rightSingularBasis A (k.castLE (hq.trans (by simpa using A.rank_le_card_width))) j

private noncomputable def leftBlock (A : Matrix (Fin n) (Fin p) ℝ) (hq : q ≤ A.rank) :=
  A * rightBlock A hq * diagonal (fun k : Fin q ↦ (singularSeq A k)⁻¹)

private theorem right_gram (A : Matrix (Fin n) (Fin p) ℝ) (hq : q ≤ A.rank) :
    (rightBlock A hq)ᵀ * rightBlock A hq = 1 := by
  let hqp : q ≤ p := hq.trans (by simpa using A.rank_le_card_width)
  ext i j
  have h := (rightSingularBasis A).inner_eq_ite (j.castLE hqp) (i.castLE hqp)
  simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mul_apply, rightBlock,
    Matrix.one_apply, eq_comm] using h

private theorem normal_block (A : Matrix (Fin n) (Fin p) ℝ) (hq : q ≤ A.rank) :
    Aᵀ * A * rightBlock A hq =
      rightBlock A hq * diagonal (fun k : Fin q ↦ singularSeq A k ^ 2) := by
  let hqp : q ≤ p := hq.trans (by simpa using A.rank_le_card_width)
  let T := toEuclideanLin A
  ext i k
  let j := k.castLE hqp
  have he := T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis finrank_euclideanSpace_fin j
  rw [← T.sq_singularValues_fin finrank_euclideanSpace_fin j] at he
  change T.adjoint (T (rightSingularBasis A j)) =
    (T.singularValues j ^ 2) • rightSingularBasis A j at he
  rw [← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial] at he
  have hc := congrArg (fun z : EuclideanSpace ℝ (Fin p) ↦ z i) he
  rw [mul_diagonal]
  change ((Aᵀ * A) *ᵥ (rightSingularBasis A j).ofLp) i = _
  rw [← mulVec_mulVec]
  simpa [T, toLpLin_apply, singularSeq, rightBlock, j, mul_comm] using hc

private theorem block_projection (A : Matrix (Fin n) (Fin p) ℝ) (hq : q ≤ A.rank) :
    A * rightBlock A hq * (rightBlock A hq)ᵀ = truncSVD A q := by
  rw [Matrix.mul_assoc, truncSVD]
  congr 1
  ext i j
  rw [Matrix.mul_apply, Matrix.sum_apply]
  let hqp : q ≤ p := hq.trans (by simpa using A.rank_le_card_width)
  apply Finset.sum_bij (fun k _ ↦ k.castLE hqp)
  · intro k _; simp
  · exact fun _ _ _ _ h ↦ Fin.castLE_injective hqp h
  · intro k hk
    exact ⟨⟨k, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro k _; rfl

private theorem block_facts (A : Matrix (Fin n) (Fin p) ℝ) (hq : q ≤ A.rank) :
    let P := leftBlock A hq
    let Q := rightBlock A hq
    let D := diagonal (fun k : Fin q ↦ singularSeq A k)
    A * Q = P * D ∧ Aᵀ * P = Q * D ∧ Pᵀ * P = 1 := by
  let s := (fun k : Fin q ↦ singularSeq A k)
  let E := diagonal fun k ↦ (s k)⁻¹
  let D := diagonal s
  let Q := rightBlock A hq
  let P := leftBlock A hq
  have hED : E * D = 1 := by
    simp [E, D, diagonal_mul_diagonal, fun k ↦ (component_pos hq k).ne', s]
  have h2 : diagonal (fun k ↦ s k ^ 2) * E = D := by
    simp [D, E, diagonal_mul_diagonal, pow_two, s, fun k ↦ (component_pos hq k).ne']
  have hL : A * Q = P * D := by
    change _ = A * Q * E * D
    rw [Matrix.mul_assoc, hED, Matrix.mul_one]
  have hR : Aᵀ * P = Q * D := by
    change Aᵀ * (A * Q * E) = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, normal_block, Matrix.mul_assoc, h2]
  refine ⟨hL, hR, ?_⟩
  change (A * Q * E)ᵀ * P = 1
  rw [transpose_mul, transpose_mul, diagonal_transpose]
  calc
    _ = E * (Qᵀ * (Aᵀ * P)) := by simp only [Matrix.mul_assoc, E]
    _ = E * ((Qᵀ * Q) * D) := by rw [hR, Matrix.mul_assoc Qᵀ]
    _ = 1 := by rw [right_gram, Matrix.one_mul, hED]

/-- If `q ≤ rank A`, there are `q` leading left and right singular vectors of `A`, with
orthonormal columns, the two singular-vector equations, and values `σ₀(A), …, σ_{q-1}(A)`. -/
theorem exists_leading_triplets (A : Matrix (Fin n) (Fin p) ℝ) (hq : q ≤ A.rank) :
    ∃ (P : Matrix (Fin n) (Fin q) ℝ) (Q : Matrix (Fin p) (Fin q) ℝ)
        (s : Fin q → ℝ),
      Pᵀ * P = 1 ∧ Qᵀ * Q = 1 ∧ A * Q = P * diagonal s ∧
        Aᵀ * P = Q * diagonal s ∧ ∀ k, s k = singularSeq A k := by
  let P := leftBlock A hq
  let Q := rightBlock A hq
  let s := fun k : Fin q ↦ singularSeq A k
  obtain ⟨hAQ, hAtP, hP⟩ := block_facts A hq
  exact ⟨P, Q, s, hP, right_gram A hq, hAQ, hAtP, fun _ ↦ rfl⟩

/-- For `A = √H X √R` and `q ≤ rank A`, the `k`-th left GMD column is
`Uₖ = X √R vₖ / σₖ` for `k < q`, where `vₖ` is the chosen unit right singular vector of `A`
and `σₖ` its positive singular value. No kernel inverse is used. -/
noncomputable def canonicalLeft (H : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (hq : q ≤ (whiten H R X).rank) :=
  X * CFC.sqrt R * rightBlock (whiten H R X) hq *
    diagonal (fun k : Fin q ↦ (singularSeq (whiten H R X) k)⁻¹)

/-- For `A = √H X √R` and `q ≤ rank A`, the `k`-th right GMD column is
`Vₖ = Xᵀ √H uₖ / σₖ` for `k < q`, where `σₖ > 0` is the singular value, `vₖ` the chosen
unit right singular vector of `A`, and `uₖ = A vₖ / σₖ`. -/
noncomputable def canonicalRight (H : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (hq : q ≤ (whiten H R X).rank) :=
  Xᵀ * CFC.sqrt H * leftBlock (whiten H R X) hq *
    diagonal (fun k : Fin q ↦ (singularSeq (whiten H R X) k)⁻¹)

private theorem lift_blocks (hq : q ≤ (whiten H R X).rank) :
    let A := whiten H R X
    let U := canonicalLeft H R X hq
    let V := canonicalRight H R X hq
    let D := diagonal (fun k : Fin q ↦ singularSeq A k)
    CFC.sqrt H * U = leftBlock A hq ∧ CFC.sqrt R * V = rightBlock A hq ∧
      U * D = X * CFC.sqrt R * rightBlock A hq ∧ V * D = Xᵀ * CFC.sqrt H * leftBlock A hq := by
  let A := whiten H R X
  let E := diagonal fun k : Fin q ↦ (singularSeq A k)⁻¹
  let D := diagonal (fun k : Fin q ↦ singularSeq A k)
  have hn (k : Fin q) : singularSeq A k ≠ 0 := (component_pos hq k).ne'
  have hED : E * D = 1 := by simp [E, D, diagonal_mul_diagonal, hn]
  have hDE : D * E = 1 := by simp [E, D, diagonal_mul_diagonal, hn]
  obtain ⟨_, hR, _⟩ := block_facts A hq
  have hAt : Aᵀ = CFC.sqrt R * (Xᵀ * CFC.sqrt H) := by
    simp only [A, whiten, transpose_mul, sqrt_transpose]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [canonicalLeft, leftBlock, whiten, Matrix.mul_assoc]
  · change CFC.sqrt R * ((Xᵀ * CFC.sqrt H * leftBlock A hq) * E) = rightBlock A hq
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hAt, hR, Matrix.mul_assoc, hDE, Matrix.mul_one]
  · change X * CFC.sqrt R * rightBlock A hq * E * D = _
    rw [Matrix.mul_assoc, hED, Matrix.mul_one]
  · change Xᵀ * CFC.sqrt H * leftBlock A hq * E * D = _
    rw [Matrix.mul_assoc, hED, Matrix.mul_one]

private theorem weighted_gram {B : Matrix (Fin n) (Fin q) ℝ} (hH : H.PosSemidef) :
    Bᵀ * H * B = (CFC.sqrt H * B)ᵀ * (CFC.sqrt H * B) := by
  rw [transpose_mul, sqrt_transpose]
  conv_lhs => rw [← CFC.sqrt_mul_sqrt_self H hH.nonneg]
  simp only [Matrix.mul_assoc]

/-- If the real square kernels `H,R` are positive definite, then
`rank(√H X √R) = rank X` for every real `n × p` data matrix `X`. -/
theorem rank_whiten_of_posDef (hH : H.PosDef) (hR : R.PosDef) (X : Matrix (Fin n) (Fin p) ℝ) :
    (whiten H R X).rank = X.rank := by
  have h {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ} (hb : B.PosDef) : IsUnit (CFC.sqrt B).det := by
    apply isUnit_iff_ne_zero.mpr
    intro hz
    have he := congrArg Matrix.det (CFC.sqrt_mul_sqrt_self B hb.posSemidef.nonneg)
    rw [det_mul, hz, zero_mul] at he
    exact hb.det_pos.ne he
  rw [whiten, rank_mul_eq_left_of_isUnit_det _ _ (h hR), rank_mul_eq_right_of_isUnit_det _ _ (h hH)]

/-- Let `H,R` be positive definite, `A = √H X √R`, and `q ≤ rank A`. Any leading `q`
singular triplets `P,Q,s` of `A`, after lifting by the inverse square roots, form a GMD
solution. Their reconstruction has weighted energy `∑ₖ sₖ²`, and the residual-energy
identity holds. -/
theorem leading_triplets_solution (hH : H.PosDef) (hR : R.PosDef)
    (hq : q ≤ (whiten H R X).rank) {P : Matrix (Fin n) (Fin q) ℝ}
    {Q : Matrix (Fin p) (Fin q) ℝ} {s : Fin q → ℝ}
    (hP : Pᵀ * P = 1) (hQ : Qᵀ * Q = 1)
    (hAQ : whiten H R X * Q = P * diagonal s)
    (hs : ∀ k, s k = singularSeq (whiten H R X) k) :
    let U := (CFC.sqrt H)⁻¹ * P
    let V := (CFC.sqrt R)⁻¹ * Q
    IsGMDSolution H R X U s V ∧
      weightedFrobSq H R (U * diagonal s * Vᵀ) = ∑ k, s k ^ 2 ∧
      weightedFrobSq H R X =
        weightedFrobSq H R (X - U * diagonal s * Vᵀ) + ∑ k, s k ^ 2 := by
  let A := whiten H R X
  let U := (CFC.sqrt H)⁻¹ * P
  let V := (CFC.sqrt R)⁻¹ * Q
  let D := diagonal s
  have unitH : IsUnit (CFC.sqrt H).det :=
    (isUnit_iff_isUnit_det _).mp ((CFC.isUnit_sqrt_iff _ hH.posSemidef.nonneg).mpr hH.isUnit)
  have unitR : IsUnit (CFC.sqrt R).det :=
    (isUnit_iff_isUnit_det _).mp ((CFC.isUnit_sqrt_iff _ hR.posSemidef.nonneg).mpr hR.isUnit)
  have hU : CFC.sqrt H * U = P := by
    simp only [U, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ unitH, Matrix.one_mul]
  have hV : CFC.sqrt R * V = Q := by
    simp only [V, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ unitR, Matrix.one_mul]
  have hfeasible : IsGMDFeasible H R U s V := by
    refine ⟨?_, ?_, fun k ↦ hs k ▸ (toEuclideanLin A).singularValues_nonneg k⟩
    · rw [weighted_gram hH.posSemidef, hU, hP]
    · rw [weighted_gram hR.posSemidef, hV, hQ]
  have hleft : X * R * V = U * D := by
    have h := hAQ
    change A * Q = P * D at h
    rw [← hV, ← hU] at h
    have h' : CFC.sqrt H * (X * R * V) = CFC.sqrt H * (U * D) := by
      simp only [A, whiten, Matrix.mul_assoc] at h
      rw [← Matrix.mul_assoc (CFC.sqrt R) (CFC.sqrt R) V,
        CFC.sqrt_mul_sqrt_self R hR.posSemidef.nonneg] at h
      simpa only [Matrix.mul_assoc] using h
    have h'' := congrArg ((CFC.sqrt H)⁻¹ * ·) h'
    simpa only [← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul_cancel_left _ _ unitH] using h''
  have hwhiten : whiten H R (U * D * Vᵀ) = P * D * Qᵀ := by
    calc
      _ = (CFC.sqrt H * U) * D * (CFC.sqrt R * V)ᵀ := by
        simp only [whiten, transpose_mul, sqrt_transpose, Matrix.mul_assoc]
      _ = _ := by rw [hU, hV]
  have hPQ : IsGMDFeasible 1 1 P s Q := by
    refine ⟨by simpa using hP, by simpa using hQ,
      fun k ↦ hs k ▸ (toEuclideanLin A).singularValues_nonneg k⟩
  have hPQres : weightedFrobSq 1 1 (A - P * D * Qᵀ) =
      weightedFrobSq 1 1 A - ∑ k, s k ^ 2 := by
    simpa only [D] using residual_eq_sub_component_energy_aux isHermitian_one isHermitian_one hPQ
      (by simpa [A, D] using hAQ)
  have hfull : weightedFrobSq 1 1 A =
      ∑ j ∈ Finset.range p, singularSeq A j ^ 2 := by
    rw [weightedFrobSq_eq_frobSq_sqrt PosSemidef.one PosSemidef.one]
    simp only [CFC.sqrt_one, Matrix.one_mul, Matrix.mul_one]
    rw [frobSq_eq_norm_sq]
    simpa [truncSVD, singularSeq] using frobenius_sub_truncSVD_sq A 0
  have hqA : q ≤ A.rank := by simpa only [A] using hq
  have hqp : q ≤ p := hqA.trans (by simpa using A.rank_le_card_width)
  have hsA (k : Fin q) : s k = singularSeq A k := by simpa only [A] using hs k
  have htail : weightedFrobSq 1 1 (A - P * D * Qᵀ) = singularTailSq A q := by
    calc
      _ = weightedFrobSq 1 1 A - ∑ k, s k ^ 2 := hPQres
      _ = (∑ j ∈ Finset.range p, singularSeq A j ^ 2) -
          ∑ k : Fin q, singularSeq A k ^ 2 := by
        rw [hfull]
        simp_rw [hsA]
      _ = (∑ j ∈ Finset.range p, singularSeq A j ^ 2) -
          ∑ j ∈ Finset.range q, singularSeq A j ^ 2 := by
        rw [Fin.sum_univ_eq_sum_range (fun j ↦ singularSeq A j ^ 2) q]
      _ = ((∑ j ∈ Finset.range q, singularSeq A j ^ 2) +
          ∑ j ∈ Finset.Ico q p, singularSeq A j ^ 2) -
          ∑ j ∈ Finset.range q, singularSeq A j ^ 2 := by
        rw [Finset.sum_range_add_sum_Ico _ hqp]
      _ = ∑ j ∈ Finset.Ico q p, singularSeq A j ^ 2 := by ring
      _ = singularTailSq A q := (singularTailSq_eq_sum_Ico A q).symm
  have htailFrob : frobSq (A - P * D * Qᵀ) = singularTailSq A q := by
    simpa [weightedFrobSq_eq_frobSq_sqrt PosSemidef.one PosSemidef.one, CFC.sqrt_one]
      using htail
  have hfrob (M : Matrix (Fin n) (Fin p) ℝ) :
      weightedFrobSq H R (X - M) = frobSq (A - whiten H R M) := by
    rw [weightedFrobSq_eq_frobSq_sqrt hH.posSemidef hR.posSemidef,
      Matrix.mul_sub, Matrix.sub_mul]
    rfl
  have hoptimal (M : Matrix (Fin n) (Fin p) ℝ) (hM : M.rank ≤ q) :
      weightedFrobSq H R (X - U * D * Vᵀ) ≤ weightedFrobSq H R (X - M) := by
    rw [hfrob, hfrob, hwhiten, htailFrob]
    exact singularTailSq_le_frobSq_sub A (whiten H R M)
      ((rank_mul_le_left _ _).trans ((rank_mul_le_right _ M).trans hM))
  have hsolution : IsGMDSolution H R X U s V :=
    ⟨hfeasible, fun U' S' V' _ ↦ hoptimal _
      ((rank_mul_le_left _ _).trans (by simpa using (U' * diagonal S').rank_le_card_width))⟩
  refine ⟨hsolution, weightedFrobSq_reconstruction hfeasible.1 hfeasible.2.1, ?_⟩
  have hres := residual_eq_sub_component_energy_aux hH.isHermitian hR.isHermitian hfeasible hleft
  linarith

private theorem canonical_feasible (hH : H.PosSemidef) (hR : R.PosSemidef)
    (hq : q ≤ (whiten H R X).rank) :
    let S := (fun k : Fin q ↦ singularSeq (whiten H R X) k)
    IsGMDFeasible H R (canonicalLeft H R X hq) S (canonicalRight H R X hq) ∧
      (∀ k, 0 < S k) ∧ Antitone S := by
  obtain ⟨hu, hv, _, _⟩ := lift_blocks hq
  refine ⟨⟨?_, ?_, fun k ↦ (component_pos hq k).le⟩, component_pos hq, ?_⟩
  · rw [weighted_gram hH, hu]; exact (block_facts _ hq).2.2
  · rw [weighted_gram hR, hv]; exact right_gram _ hq
  · exact fun _ _ hij ↦ (toEuclideanLin (whiten H R X)).singularValues_antitone hij

/-- For positive semidefinite `H,R`, set `A = √H X √R` and suppose `q ≤ rank A`. With
`D = diag(σₖ(A) : k < q)` and the canonical lifted factors `U = canonicalLeft H R X hq`,
`V = canonicalRight H R X hq`, one has `X R V = U D`, `V D = Xᵀ H U` and
`X R Xᵀ H U = U D²`. For singular kernels these conclusions need not hold for other minimizers. -/
theorem canonical_duality (hH : H.PosSemidef) (hR : R.PosSemidef) (hq : q ≤ (whiten H R X).rank) :
    let U := canonicalLeft H R X hq
    let V := canonicalRight H R X hq
    let D := diagonal (fun k : Fin q ↦ singularSeq (whiten H R X) k)
    X * R * V = U * D ∧ V * D = Xᵀ * H * U ∧ X * R * Xᵀ * H * U = U * D ^ 2 := by
  obtain ⟨hu, hv, hU, hV⟩ := lift_blocks hq
  have hL : X * R * canonicalRight H R X hq = _ := calc
    _ = X * CFC.sqrt R * (CFC.sqrt R * canonicalRight H R X hq) := by
      rw [← Matrix.mul_assoc, Matrix.mul_assoc X (CFC.sqrt R), CFC.sqrt_mul_sqrt_self R hR.nonneg]
    _ = _ := (congrArg (X * CFC.sqrt R * ·) hv).trans hU.symm
  have hRt : _ = Xᵀ * H * canonicalLeft H R X hq := calc
    _ = Xᵀ * CFC.sqrt H * leftBlock (whiten H R X) hq := hV
    _ = Xᵀ * H * canonicalLeft H R X hq := by
      rw [← hu]; simp only [← Matrix.mul_assoc, Matrix.mul_assoc Xᵀ (CFC.sqrt H),
        CFC.sqrt_mul_sqrt_self H hH.nonneg]
  exact ⟨hL, hRt, eigen_equation_of_duality hL hRt⟩

private theorem whiten_canonical (hq : q ≤ (whiten H R X).rank) :
    whiten H R (canonicalLeft H R X hq * diagonal (fun k : Fin q ↦ singularSeq (whiten H R X) k) *
      (canonicalRight H R X hq)ᵀ) = truncSVD (whiten H R X) q := by
  obtain ⟨hu, hv, _, _⟩ := lift_blocks hq
  let A := whiten H R X
  let D := diagonal (fun k : Fin q ↦ singularSeq A k)
  let U := canonicalLeft H R X hq
  let V := canonicalRight H R X hq
  calc
    _ = (CFC.sqrt H * U) * D * (CFC.sqrt R * V)ᵀ := by
      simp only [whiten, transpose_mul, sqrt_transpose, Matrix.mul_assoc, U, V, D, A]
    _ = A * rightBlock A hq * (rightBlock A hq)ᵀ := by rw [hu, hv, ← (block_facts A hq).1]
    _ = _ := block_projection A hq

/-- Let `H,R` be positive semidefinite, `A = √H X √R`, and `q ≤ rank A`. For the canonical
factors `U,V`, write `Y = U diag(σ₀(A), …, σ_{q−1}(A)) Vᵀ` and `w(E) = tr(E R Eᵀ H)`.
Then `w(X−Y) = ∑_{j≥q} σⱼ(A)² ≤ w(X−M)` for every `M` of rank at most `q`. This is the
square-root construction of Allen, Grosenick and Taylor (2014) for Escoufier's decomposition. -/
theorem canonical_optimal (hH : H.PosSemidef) (hR : R.PosSemidef) (hq : q ≤ (whiten H R X).rank) :
    let A := whiten H R X
    let Y := canonicalLeft H R X hq * diagonal (fun k : Fin q ↦ singularSeq A k) *
      (canonicalRight H R X hq)ᵀ
    weightedFrobSq H R (X - Y) = singularTailSq A q ∧
      ∀ M : Matrix (Fin n) (Fin p) ℝ, M.rank ≤ q →
        weightedFrobSq H R (X - Y) ≤ weightedFrobSq H R (X - M) := by
  let A := whiten H R X
  have hf (M : Matrix (Fin n) (Fin p) ℝ) : weightedFrobSq H R (X - M) =
      frobSq (A - whiten H R M) := by
    rw [weightedFrobSq_eq_frobSq_sqrt hH hR, Matrix.mul_sub, Matrix.sub_mul]; rfl
  dsimp only
  have he := whiten_canonical hq
  rw [hf, he, frobSq_eq_norm_sq, frobenius_sub_truncSVD_sq, ← singularTailSq_eq_sum_Ico]
  refine ⟨rfl, fun M hm ↦ ?_⟩
  rw [hf]
  exact singularTailSq_le_frobSq_sub _ _ ((rank_mul_le_left _ _).trans ((rank_mul_le_right _
    M).trans hm))

private theorem reconstruction_rank_le (U : Matrix (Fin n) (Fin q) ℝ) (S : Fin q → ℝ)
    (V : Matrix (Fin p) (Fin q) ℝ) : (U * diagonal S * Vᵀ).rank ≤ q :=
  (rank_mul_le_left _ _).trans (by simpa using (U * diagonal S).rank_le_card_width)

private theorem solution_of_rank_optimal (hf : IsGMDFeasible H R U S V)
    (hm : ∀ M : Matrix (Fin n) (Fin p) ℝ, M.rank ≤ q →
      weightedFrobSq H R (X - U * diagonal S * Vᵀ) ≤ weightedFrobSq H R (X - M)) :
    IsGMDSolution H R X U S V :=
  ⟨hf, fun U' S' V' _ ↦ hm _ (reconstruction_rank_le U' S' V')⟩

/-- Let `H,R` be positive semidefinite, `A = √H X √R` and `q ≤ rank A`. The canonical factors
`U,V`, with `Sᵢ = σᵢ(A)` for `i < q`, minimize `tr(E R Eᵀ H)` for `E = X − U diag(S) Vᵀ`
among `Uᵀ H U = Vᵀ R V = Iq`, `Sᵢ ≥ 0`. -/
theorem canonical_solution (hH : H.PosSemidef) (hR : R.PosSemidef) (hq : q ≤ (whiten H R X).rank) :
    IsGMDSolution H R X (canonicalLeft H R X hq) (fun k : Fin q ↦ singularSeq (whiten H R X) k)
      (canonicalRight H R X hq) :=
  solution_of_rank_optimal (canonical_feasible hH hR hq).1 (canonical_optimal hH hR hq).2

/-- For `q ≤ rank X` there exist minimizers `U,S,V` of `‖X − U diag(S) Vᵀ‖²_F` under
`UᵀU = VᵀV = Iq` and `Sᵢ ≥ 0`. They have `Sᵢ = σᵢ(X)` for `i < q`, all positive and
nonincreasing; `U diag(S) Vᵀ` is the chosen rank-`q` truncated SVD, and its squared residual
is exactly `∑_{j≥q} σⱼ(X)²`. -/
theorem identity_gmd (X : Matrix (Fin n) (Fin p) ℝ) (hq : q ≤ X.rank) :
    ∃ (U : Matrix (Fin n) (Fin q) ℝ) (S : Fin q → ℝ) (V : Matrix (Fin p) (Fin q) ℝ),
      IsGMDSolution 1 1 X U S V ∧ S = (fun k : Fin q ↦ singularSeq X k) ∧ (∀ k, 0 < S k) ∧
      Antitone S ∧ U * diagonal S * Vᵀ = truncSVD X q ∧
      weightedFrobSq 1 1 (X - U * diagonal S * Vᵀ) = singularTailSq X q := by
  have hw (Y : Matrix (Fin n) (Fin p) ℝ) : whiten 1 1 Y = Y := by simp [whiten, CFC.sqrt_one]
  have hr : q ≤ (whiten 1 1 X).rank := (hw X).symm ▸ hq
  obtain ⟨_, hs, ha⟩ := canonical_feasible PosSemidef.one PosSemidef.one hr
  refine ⟨_, (fun k : Fin q ↦ singularSeq (whiten 1 1 X) k), _,
    canonical_solution PosSemidef.one PosSemidef.one hr,
    congrArg (fun A ↦ fun k : Fin q ↦ singularSeq A k) (hw X), hs, ha, ?_, ?_⟩
  · exact (hw _).symm.trans ((whiten_canonical hr).trans (congrArg (truncSVD · q) (hw X)))
  · exact (canonical_optimal PosSemidef.one PosSemidef.one hr).1.trans
      (congrArg (singularTailSq · q) (hw X))

/-- For any real `n × p` data matrix `X`, square real `H,R` of sizes `n,p`, and real
`a ≠ 0`, `a ∈ spectrum(X R Xᵀ H)` if and only if `a ∈ spectrum(Xᵀ H X R)`. -/
theorem mem_spectrum_kernel_cycle {a : ℝ} (ha : a ≠ 0) (X : Matrix (Fin n) (Fin p) ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ) :
    a ∈ spectrum ℝ (X * R * Xᵀ * H) ↔ a ∈ spectrum ℝ (Xᵀ * H * X * R) := by
  have aux {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) (B : Matrix (Fin k) (Fin m) ℝ)
      (h : k ≤ m) : a ∈ spectrum ℝ (A * B) ↔ a ∈ spectrum ℝ (B * A) := by
    rw [mem_spectrum_iff_isRoot_charpoly, mem_spectrum_iff_isRoot_charpoly,
      charpoly_mul_comm_of_le A B (by simpa using h)]
    simp [Polynomial.IsRoot.def, ha]
  rw [Matrix.mul_assoc (X * R), Matrix.mul_assoc (Xᵀ * H)]
  rcases le_total p n with h | h
  · exact aux _ _ h
  · exact (aux _ _ h).symm

/-- For a loading matrix `V` and sample `x` in the identity variable metric, the biplot
coordinates are `Vᵀ x`: coordinate `k` is `∑ⱼ xⱼ Vⱼₖ`. This also projects a new sample. -/
@[expose]
noncomputable def biplotSampleCoords (V : Matrix (Fin p) (Fin q) ℝ) (x : Fin p → ℝ) := Vᵀ *ᵥ x

/-- For loading matrix `V`, variable `j` has arrow `Vᵀ eⱼ` in the identity variable metric,
where `eⱼ` is its coordinate unit vector. Its `k`-th coordinate is `Vⱼₖ`. -/
@[expose]
noncomputable def biplotVarCoords (V : Matrix (Fin p) (Fin q) ℝ) (j : Fin p) :=
  biplotSampleCoords V (Pi.single j 1)

/-- Let `H,R` be symmetric, `Uᵀ H U = Vᵀ R V = Iq`, `Sᵢ ≥ 0` for all `i`, and
`X R V = U D` with `D = diag(S)`. For `w(Y) = tr(Y R Yᵀ H)`, the energy identity is
`w(X − U D Vᵀ) = w(X) − ∑ᵢ Sᵢ²`. -/
theorem residual_eq_sub_component_energy (hH : H.IsHermitian) (hR : R.IsHermitian)
    (hf : IsGMDFeasible H R U S V) (hd : X * R * V = U * diagonal S) :
    weightedFrobSq H R (X - U * diagonal S * Vᵀ) = weightedFrobSq H R X - ∑ k, S k ^ 2 :=
  residual_eq_sub_component_energy_aux hH hR hf hd

/-- For real values `S₀,…,S_{q−1}`, a prefix `k ≤ q`, and total energy `t`, the explained
fraction is `(∑_{i<k} Sᵢ²) / t`. It is zero at `t = 0` by totalized division; interpretation
as a proportion requires positive total energy. -/
@[expose]
noncomputable def explainedFraction (S : Fin q → ℝ) {k : ℕ} (hk : k ≤ q) (total : ℝ) : ℝ :=
  (∑ i : Fin k, S (i.castLE hk) ^ 2) / total

private theorem explainedFraction_mem_Icc {k : ℕ} (hk : k ≤ q) (hH : H.PosSemidef)
    (ht : 0 < weightedFrobSq H 1 X)
    (hr : weightedFrobSq H 1 (X - U * diagonal S * Vᵀ) = weightedFrobSq H 1 X - ∑ i, S i ^ 2) :
    explainedFraction S hk (weightedFrobSq H 1 X) ∈ Set.Icc 0 1 := by
  have hsum := weightedFrobSq_nonneg hH PosSemidef.one (X - U * diagonal S * Vᵀ)
  rw [hr, sub_nonneg] at hsum
  refine ⟨div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ht.le, (div_le_one ht).mpr ?_⟩
  apply le_trans _ hsum
  rw [← Finset.sum_image (f := fun i ↦ S i ^ 2) (Fin.castLE_injective hk).injOn]
  exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg (S i)

open scoped Matrix.Norms.Frobenius in
private theorem full_energy_eq_sum (hH : H.PosSemidef) (hf : IsGMDFeasible H 1 U S V)
    (hr : weightedFrobSq H 1 (X - U * diagonal S * Vᵀ) = 0) :
    weightedFrobSq H 1 X = ∑ k, S k ^ 2 := by
  let Y := U * diagonal S * Vᵀ
  have he (M : Matrix (Fin n) (Fin p) ℝ) : weightedFrobSq H 1 M = frobSq (CFC.sqrt H * M) := by
    simpa only [CFC.sqrt_one, Matrix.mul_one] using
      weightedFrobSq_eq_frobSq_sqrt hH PosSemidef.one M
  change weightedFrobSq H 1 (X - Y) = 0 at hr
  rw [he, frobSq_eq_norm_sq] at hr
  have hxy := norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hr)
  rw [Matrix.mul_sub, sub_eq_zero] at hxy
  rw [he, hxy, ← he, weightedFrobSq, cross_trace Y, gram_diagonal hf.1 hf.2.1]
  simp [pow_two]

/-- If the columns of `V` are orthonormal, the sum of the squared component values is the
sum over variables of their squared loading contributions. -/
theorem sum_variable_energies (hV : Vᵀ * V = 1) (S : Fin q → ℝ) :
    (∑ k, S k ^ 2) = ∑ j, ∑ k, V j k ^ 2 * S k ^ 2 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk := congrArg (fun B : Matrix (Fin q) (Fin q) ℝ ↦ B k k) hV
  have he : ∑ j, V j k ^ 2 = 1 := by simpa [Matrix.mul_apply, pow_two] using hk
  rw [← Finset.sum_mul, he, one_mul]

/-- For real loadings `V`, values `S`, and total `t`, the covariance-form share of variable
`j` is `(∑ₖ Vⱼₖ² Sₖ²) / t`. It is zero at `t = 0` by totalized division. -/
@[expose]
noncomputable def variableShare (V : Matrix (Fin p) (Fin q) ℝ) (S : Fin q → ℝ) (total : ℝ)
    (j : Fin p) : ℝ := (∑ k, V j k ^ 2 * S k ^ 2) / total

/-- Let `H` be positive semidefinite and `R = I`. Suppose `Uᵀ H U = Vᵀ V = Iq`,
`Sₖ ≥ 0` for every `k`, `w(X − U diag(S) Vᵀ) = 0`, and `t = w(X) > 0`, where
`w(Y) = tr(Y Yᵀ H)`. The shares `aⱼ = (∑ₖ Vⱼₖ² Sₖ²) / t` satisfy `aⱼ ≥ 0` and `∑ⱼ aⱼ = 1`. -/
theorem variableShares_partition (hH : H.PosSemidef) (hf : IsGMDFeasible H 1 U S V)
    (hr : weightedFrobSq H 1 (X - U * diagonal S * Vᵀ) = 0) (ht : 0 < weightedFrobSq H 1 X) :
    (∀ j, 0 ≤ variableShare V S (weightedFrobSq H 1 X) j) ∧
      ∑ j, variableShare V S (weightedFrobSq H 1 X) j = 1 := by
  refine ⟨fun j ↦ div_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
    ht.le, ?_⟩
  simp only [variableShare, ← Finset.sum_div]
  rw [← sum_variable_energies (by simpa using hf.2.1), ← full_energy_eq_sum hH hf hr,
    div_self ht.ne']

/-- For positive semidefinite `H,R` and `q ≤ rank A`, where `A = √H X √R`, there exists
a minimizer of `w(X−U D Vᵀ)` under `Uᵀ H U = Vᵀ R V = Iq`, `D = diag(S)`, `Sᵢ ≥ 0`,
with `w(E) = tr(E R Eᵀ H)`. Its values are positive and nonincreasing. It satisfies `X R V = U D`,
`V D = Xᵀ H U`, and `X R Xᵀ H U = U D²`; its residual is `∑_{j≥q} σⱼ(A)² ≤ w(X−M)` for
every `M` of rank at most `q`. This attains Equation 3 and proves Proposition 1 for this solution
(Wang et al., 2019; Escoufier, 2006; Allen, Grosenick and Taylor, 2014). -/
theorem exists_gmd (hH : H.PosSemidef) (hR : R.PosSemidef) (hq : q ≤ (whiten H R X).rank) :
    ∃ (U : Matrix (Fin n) (Fin q) ℝ) (S : Fin q → ℝ) (V : Matrix (Fin p) (Fin q) ℝ),
      IsGMDSolution H R X U S V ∧ (∀ k, 0 < S k) ∧ Antitone S ∧
      X * R * V = U * diagonal S ∧ V * diagonal S = Xᵀ * H * U ∧
      X * R * Xᵀ * H * U = U * diagonal S ^ 2 ∧
      weightedFrobSq H R (X - U * diagonal S * Vᵀ) = singularTailSq (whiten H R X) q ∧
      ∀ M : Matrix (Fin n) (Fin p) ℝ, M.rank ≤ q →
        weightedFrobSq H R (X - U * diagonal S * Vᵀ) ≤ weightedFrobSq H R (X - M) := by
  obtain ⟨_, hs, ha⟩ := canonical_feasible hH hR hq
  obtain ⟨hl, hr, he⟩ := canonical_duality hH hR hq
  have opt := canonical_optimal hH hR hq
  exact ⟨_, _, _, canonical_solution hH hR hq, hs, ha, hl, hr, he, opt⟩

/-- For positive semidefinite `H` and identity variable kernel, let `A = √H X` and
`t = tr(X Xᵀ H)`. If `k ≤ q ≤ rank A` and `t > 0`, then
`0 ≤ (∑_{i<k} σᵢ(A)²) / t ≤ 1`. Taking `k = 2` gives the two-axis display. -/
theorem canonical_explainedFraction {k : ℕ} (hH : H.PosSemidef) (hq : q ≤ (whiten H 1 X).rank)
    (hk : k ≤ q) (ht : 0 < weightedFrobSq H 1 X) :
    explainedFraction (fun k : Fin q ↦ singularSeq (whiten H 1 X) k) hk (weightedFrobSq H 1 X) ∈
      Set.Icc 0 1 := by
  exact explainedFraction_mem_Icc hk hH ht
    (residual_eq_sub_component_energy hH.isHermitian isHermitian_one
      (canonical_feasible hH PosSemidef.one hq).1 (canonical_duality hH PosSemidef.one hq).1)

private theorem extend_orthonormal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {r : ℕ} (hr : r ≤ q) (hq : q ≤ Module.finrank ℝ E)
    {v : Fin r → E} (hv : Orthonormal ℝ v) :
    ∃ w : Fin q → E, Orthonormal ℝ w ∧ ∀ i, w (i.castLE hr) = v i := by
  classical
  let d := Module.finrank ℝ E
  let s : Set (Fin d) := {i | i.val < r}
  let f : Fin d → E := fun i ↦ if hi : i.val < r then v ⟨i, hi⟩ else 0
  let e : s → Fin r := fun i ↦ ⟨i.val, i.property⟩
  have he : Function.Injective e := fun _ _ h ↦
    Subtype.ext (Fin.ext (congrArg (Fin.val (n := r)) h))
  have hf : Orthonormal ℝ (s.domRestrict f) := by
    convert hv.comp e he using 1
    funext i
    have hi : i.val.val < r := i.property
    simp only [Set.domRestrict_apply, f, dite_eq_left hi, Function.comp_apply, e]
  obtain ⟨b, hb⟩ := hf.exists_orthonormalBasis_extension_of_card_eq (Fintype.card_fin d).symm
  refine ⟨fun i ↦ b (i.castLE hq), b.orthonormal.comp _ (Fin.castLE_injective hq), ?_⟩
  intro i
  change b ((i.castLE hr).castLE hq) = _
  rw [hb _ (show ((i.castLE hr).castLE hq) ∈ s from i.isLt)]
  simp [f, i.isLt]

private theorem euclidean_range_rank (A : Matrix (Fin n) (Fin p) ℝ) :
    Module.finrank ℝ (toEuclideanLin A).range = A.rank :=
  (A.rank_eq_finrank_range_toLin (EuclideanSpace.basisFun _ ℝ).toBasis
    (EuclideanSpace.basisFun _ ℝ).toBasis).symm

private theorem extend_weighted_frame {r : ℕ} {F : Matrix (Fin n) (Fin r) ℝ}
    (hH : H.PosSemidef) (hF : Fᵀ * H * F = 1) (hr : r ≤ q) (hq : q ≤ H.rank) :
    ∃ G : Matrix (Fin n) (Fin q) ℝ, Gᵀ * H * G = 1 ∧ ∀ i, G.col (i.castLE hr) = F.col i := by
  classical
  let T := toEuclideanLin (CFC.sqrt H)
  let W := T.range
  let x (i : Fin r) := WithLp.toLp 2 (F.col i)
  let v (i : Fin r) : W := ⟨T (x i), x i, rfl⟩
  have hdim : q ≤ Module.finrank ℝ W := by
    have hs := rank_transpose_mul_self (CFC.sqrt H)
    rw [sqrt_transpose, CFC.sqrt_mul_sqrt_self H hH.nonneg] at hs
    exact (hq.trans hs.le).trans (euclidean_range_rank _).ge
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    change inner ℝ (T (x i)) (T (x j)) = _
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [weighted_gram hH] at hF
    change ((CFC.sqrt H * F)ᵀ * (CFC.sqrt H * F)) j i = _
    simp only [hF, Matrix.one_apply, eq_comm]
  obtain ⟨w, hw, hwv⟩ := extend_orthonormal hr hdim hv
  choose y hy using fun i ↦ (w i).property
  let g (i : Fin q) := if hi : i.val < r then x ⟨i, hi⟩ else y i
  have hg (i : Fin q) : T (g i) = (w i).val := by
    dsimp only [g]; split_ifs with hi
    · exact congrArg Subtype.val (hwv ⟨i, hi⟩).symm
    · exact hy i
  let G : Matrix (Fin n) (Fin q) ℝ := of fun a i ↦ g i a
  refine ⟨G, ?_, fun i ↦ ?_⟩
  · rw [weighted_gram hH]
    ext i j
    have hij := orthonormal_iff_ite.mp hw j i
    change inner ℝ (w j).val (w i).val = _ at hij
    rw [← hg, ← hg, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hij
    change ((CFC.sqrt H * G)ᵀ * (CFC.sqrt H * G)) i j = _ at hij
    simp only [hij, Matrix.one_apply, eq_comm]
  · funext a
    change (g (i.castLE hr)) a = _
    simp [g, x, i.isLt]

private theorem component_zero {A : Matrix (Fin n) (Fin p) ℝ} (k : ℕ) (hk : A.rank ≤ k) :
    (toEuclideanLin A).singularValues k = 0 :=
  (toEuclideanLin A).singularValues_eq_zero_iff_le_finrank_range.mpr
    ((euclidean_range_rank A).le.trans hk)

private theorem pad_reconstruction {r : ℕ} (hr : r ≤ q) (s : ℕ → ℝ)
    (hzero : ∀ k : Fin q, r ≤ k.val → s k = 0)
    {P : Matrix (Fin n) (Fin r) ℝ} {Q : Matrix (Fin p) (Fin r) ℝ}
    (hu : ∀ k, U.col (k.castLE hr) = P.col k) (hv : ∀ k, V.col (k.castLE hr) = Q.col k) :
    U * diagonal (fun k ↦ s k.val) * Vᵀ = P * diagonal (fun k ↦ s k.val) * Qᵀ := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply (M := P * diagonal _) (N := Qᵀ)]
  simp only [mul_diagonal, transpose_apply]
  let f (k : Fin q) := U i k * s k * V j k
  calc
    _ = ∑ k ∈ Finset.univ.image (Fin.castLE hr), f k := by
      apply (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro k _ hk
      have hkr : r ≤ k.val := by
        by_contra! h
        exact hk (Finset.mem_image.mpr ⟨⟨k, h⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [hzero k hkr]
    _ = _ := by
      rw [Finset.sum_image (Fin.castLE_injective hr).injOn]
      exact Finset.sum_congr rfl fun k _ ↦ by
        change U.col (k.castLE hr) i * s k * V.col (k.castLE hr) j = _
        rw [hu, hv]; rfl

private theorem tail_min_rank (A : Matrix (Fin n) (Fin p) ℝ) (q : ℕ) :
    singularTailSq A (min q A.rank) = singularTailSq A q := by
  rcases le_total q A.rank with h | h
  · rw [min_eq_left h]
  rw [min_eq_right h, singularTailSq_eq_sum_Ico, singularTailSq_eq_sum_Ico]
  have hz (k : ℕ) (hk : A.rank ≤ k) : ∑ j ∈ Finset.Ico k p, (toEuclideanLin A).singularValues j ^
      2 = 0 := Finset.sum_eq_zero fun j hj ↦ by
    rw [component_zero j (hk.trans (Finset.mem_Ico.mp hj).1), zero_pow (by decide : 2 ≠ 0)]
  rw [hz _ le_rfl, hz _ h]

/-- For positive semidefinite `H,R`, if `q ≤ rank H` and `q ≤ rank R`, there exist `U,S,V`
minimizing `w(X − U diag(S) Vᵀ)` under `Uᵀ H U = Vᵀ R V = Iq` and `Sᵢ ≥ 0`, where
`w(E) = tr(E R Eᵀ H)`. For `A = √H X √R`, the values are the nonincreasing `Sᵢ = σᵢ(A)`
for `i < q`, including zeros beyond `rank A`. The residual is `∑_{j≥q} σⱼ(A)² ≤ w(X−M)`
for every `M` of rank at most `q`. -/
theorem exists_gmd_of_le_rank (hH : H.PosSemidef) (hR : R.PosSemidef) (hqH : q ≤ H.rank)
    (hqR : q ≤ R.rank) (X : Matrix (Fin n) (Fin p) ℝ) :
    ∃ (U : Matrix (Fin n) (Fin q) ℝ) (S : Fin q → ℝ) (V : Matrix (Fin p) (Fin q) ℝ),
      IsGMDSolution H R X U S V ∧ Antitone S ∧ S = (fun k : Fin q ↦ singularSeq (whiten H R X) k) ∧
      weightedFrobSq H R (X - U * diagonal S * Vᵀ) = singularTailSq (whiten H R X) q ∧
      ∀ M : Matrix (Fin n) (Fin p) ℝ, M.rank ≤ q →
        weightedFrobSq H R (X - U * diagonal S * Vᵀ) ≤ weightedFrobSq H R (X - M) := by
  let A := whiten H R X
  let r := min q A.rank
  have hr : r ≤ A.rank := min_le_right ..
  have hrq : r ≤ q := min_le_left ..
  have hf := (canonical_feasible hH hR hr).1
  obtain ⟨U, hU, hu⟩ := extend_weighted_frame hH hf.1 hrq hqH
  obtain ⟨V, hV, hv⟩ := extend_weighted_frame hR hf.2.1 hrq hqR
  let T := toEuclideanLin A
  have hz (k : Fin q) (hk : r ≤ k.val) : T.singularValues k = 0 := by
    apply component_zero
    dsimp [r] at hk
    omega
  have hpad := pad_reconstruction hrq T.singularValues hz hu hv
  have he : weightedFrobSq H R (X - U * diagonal (fun k : Fin q ↦ singularSeq A k) * Vᵀ) =
      singularTailSq A q := by
    rw [show U * diagonal (fun k : Fin q ↦ singularSeq A k) * Vᵀ = _ from hpad]
    exact (canonical_optimal hH hR hr).1.trans (tail_min_rank A q)
  have opt (M : Matrix (Fin n) (Fin p) ℝ) (hm : M.rank ≤ q) :
      weightedFrobSq H R (X - U * diagonal (fun k : Fin q ↦ singularSeq A k) * Vᵀ) ≤
        weightedFrobSq H R (X - M) := by
    rw [he, weightedFrobSq_eq_frobSq_sqrt hH hR, Matrix.mul_sub, Matrix.sub_mul]
    exact singularTailSq_le_frobSq_sub _ _ ((rank_mul_le_left _ _).trans ((rank_mul_le_right _
      M).trans hm))
  exact ⟨U, _, V, solution_of_rank_optimal ⟨hU, hV, fun k ↦ T.singularValues_nonneg k⟩ opt,
    fun _ _ hij ↦ T.singularValues_antitone hij, rfl, he, opt⟩

private theorem frobSq_transpose (A : Matrix (Fin n) (Fin p) ℝ) : frobSq Aᵀ = frobSq A := by
  rw [frobSq, Finset.sum_comm]
  rfl

private theorem frobSq_add_orth {E T : Matrix (Fin n) (Fin p) ℝ} (h : Eᵀ * T = 0) :
    frobSq (E + T) = frobSq E + frobSq T := by
  have gram (M : Matrix (Fin n) (Fin p) ℝ) : frobSq M = (Mᵀ * M).trace := by
    rw [← trace_gram, trace_mul_comm]
  have ht : Tᵀ * E = 0 := by
    simpa only [transpose_mul, transpose_transpose, transpose_zero] using congrArg transpose h
  rw [gram, transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h, ht, add_zero,
    zero_add, trace_add, gram E, gram T]

-- Projecting onto the columns of L is the unique least-squares fit in that subspace.
open scoped Matrix.Norms.Frobenius in
private theorem coefficients_of_best_fit (A : Matrix (Fin n) (Fin p) ℝ)
    (L : Matrix (Fin n) (Fin q) ℝ) (W : Matrix (Fin q) (Fin p) ℝ) (hL : Lᵀ * L = 1)
    (best : ∀ M : Matrix (Fin n) (Fin p) ℝ, M.rank ≤ q → frobSq (A - L * W) ≤ frobSq (A - M)) :
    Lᵀ * A = W := by
  let C := Lᵀ * A
  let E := A - L * C
  let T := L * (C - W)
  have perp : Lᵀ * E = 0 := by
    simp only [E, Matrix.mul_sub, ← Matrix.mul_assoc Lᵀ, hL, Matrix.one_mul, C, sub_self]
  have h : Eᵀ * L = 0 := by
    simpa only [transpose_mul, transpose_transpose, transpose_zero] using congrArg transpose perp
  have ht : Eᵀ * T = 0 := by rw [← Matrix.mul_assoc, h, Matrix.zero_mul]
  have splitFit : A - L * W = E + T := by dsimp only [E, T]; rw [Matrix.mul_sub]; abel
  have hb := best (L * C) ((rank_mul_le_left ..).trans (by simpa using L.rank_le_card_width))
  change frobSq (A - L * W) ≤ frobSq E at hb
  rw [splitFit, frobSq_add_orth ht] at hb
  have hz : T = 0 := by
    rw [frobSq_eq_norm_sq T] at hb
    have hsq : ‖T‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hz' := congrArg (Lᵀ * ·) hz
  simpa only [T, ← Matrix.mul_assoc Lᵀ, hL, Matrix.one_mul, Matrix.mul_zero, sub_eq_zero, C]
    using hz'

private theorem frame_rank_le {F : Matrix (Fin n) (Fin q) ℝ} (hf : Fᵀ * H * F = 1) :
    q ≤ H.rank := by
  have h := (rank_mul_le_left (Fᵀ * H) F).trans (rank_mul_le_right Fᵀ H)
  simpa only [hf, rank_one, Fintype.card_fin] using h

private theorem transformed_best_fit (hH : H.PosSemidef) (hR : R.PosSemidef)
    (hs : IsGMDSolution H R X U S V) :
    let A := whiten H R X
    let B := (CFC.sqrt H * U) * diagonal S * (CFC.sqrt R * V)ᵀ
    ∀ M : Matrix (Fin n) (Fin p) ℝ, M.rank ≤ q → frobSq (A - B) ≤ frobSq (A - M) := by
  obtain ⟨U', S', V', sol, _, _, htail, _⟩ := exists_gmd_of_le_rank hH hR
    (frame_rank_le hs.1.1) (frame_rank_le hs.1.2.1) X
  have h := (hs.2 U' S' V' sol.1).trans_eq htail
  rw [weightedFrobSq_eq_frobSq_sqrt hH hR, Matrix.mul_sub, Matrix.sub_mul] at h
  intro A B M hM
  apply le_trans _ (singularTailSq_le_frobSq_sub A M hM)
  simpa only [A, B, whiten, transpose_mul, sqrt_transpose, Matrix.mul_assoc] using h

/-- For positive semidefinite `H,R`, every minimizer `(U,S,V)` of the weighted residual
`tr(E R Eᵀ H)`, `E = X − U D Vᵀ`, under `Uᵀ H U = Vᵀ R V = I`, `D = diag(S)` with `Sᵢ ≥ 0`,
satisfies `H (X R V) = H (U D)` and `R (V D) = R (Xᵀ H U)`. Thus the two vector equations
hold modulo the corresponding kernel, including for zero or repeated component values. -/
theorem IsGMDSolution.weighted_duality (hs : IsGMDSolution H R X U S V)
    (hH : H.PosSemidef) (hR : R.PosSemidef) :
    H * (X * R * V) = H * (U * diagonal S) ∧ R * (V * diagonal S) = R * (Xᵀ * H * U) := by
  let A := whiten H R X
  let L := CFC.sqrt H * U
  let K := CFC.sqrt R * V
  let D := diagonal S
  have hL : Lᵀ * L = 1 := (weighted_gram hH).symm.trans hs.1.1
  have hK : Kᵀ * K = 1 := (weighted_gram hR).symm.trans hs.1.2.1
  have best : ∀ M : Matrix (Fin n) (Fin p) ℝ, M.rank ≤ q →
      frobSq (A - L * D * Kᵀ) ≤ frobSq (A - M) := transformed_best_fit hH hR hs
  have leftEq : Lᵀ * A = D * Kᵀ := coefficients_of_best_fit A L _ hL (by
    simpa only [Matrix.mul_assoc] using best)
  have rightEq : Kᵀ * Aᵀ = D * Lᵀ := by
    apply coefficients_of_best_fit Aᵀ K _ hK
    intro M hM
    have hb := best Mᵀ (by rwa [rank_transpose])
    simpa only [← frobSq_transpose (Aᵀ - M), ← frobSq_transpose (Aᵀ - K * (D * Lᵀ)),
      transpose_sub, transpose_mul, transpose_transpose, D, diagonal_transpose] using hb
  have tL := congrArg transpose leftEq
  have tR := congrArg transpose rightEq
  simp only [transpose_mul, transpose_transpose, D, diagonal_transpose] at tL tR
  have hh := CFC.sqrt_mul_sqrt_self H hH.nonneg
  have hr := CFC.sqrt_mul_sqrt_self R hR.nonneg
  constructor
  · have h := congrArg (CFC.sqrt H * ·) tR
    simpa only [A, whiten, L, K, ← Matrix.mul_assoc, hh,
      Matrix.mul_assoc (CFC.sqrt H * CFC.sqrt H * X) (CFC.sqrt R),
      Matrix.mul_assoc (H * X) (CFC.sqrt R), hr] using h
  · have h := congrArg (CFC.sqrt R * ·) tL.symm
    simpa only [A, whiten, L, K, transpose_mul, sqrt_transpose, ← Matrix.mul_assoc, hr,
      Matrix.mul_assoc (R * Xᵀ) (CFC.sqrt H), hh] using h

/-- For positive definite `H,R`, let `(U,S,V)` minimize `tr(E R Eᵀ H)`, `E = X − U D Vᵀ`,
over `Uᵀ H U = Vᵀ R V = I` and `D = diag(S)` with `Sᵢ ≥ 0`. Then `X R V = U D`, `V D = Xᵀ H U`,
and `X R Xᵀ H U = U D²` (Wang et al., Proposition 1). No spectral gap, positivity of `Sᵢ`,
or choice of singular vectors is required. -/
theorem IsGMDSolution.duality (hs : IsGMDSolution H R X U S V) (hH : H.PosDef) (hR : R.PosDef) :
    X * R * V = U * diagonal S ∧ V * diagonal S = Xᵀ * H * U ∧
      X * R * Xᵀ * H * U = U * diagonal S ^ 2 := by
  obtain ⟨hl, hr⟩ := hs.weighted_duality hH.posSemidef hR.posSemidef
  have leftEq := congrArg (H⁻¹ * ·) hl
  have rightEq := congrArg (R⁻¹ * ·) hr
  simp only [nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hH.det_pos.ne')] at leftEq
  simp only [nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hR.det_pos.ne')] at rightEq
  exact ⟨leftEq, rightEq, eigen_equation_of_duality leftEq rightEq⟩

private theorem IsGMDSolution.ordered_values_identity
    {A : Matrix (Fin n) (Fin p) ℝ} (hs : IsGMDSolution 1 1 A U S V) (hS : Antitone S) :
    ∀ k, S k = singularSeq A k := by
  classical
  let T := toEuclideanLin A
  let N := T.adjoint.comp T
  let v (k : Fin q) : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (V.col k)
  have hqp : q ≤ p := by
    have h := frame_rank_le hs.1.2.1
    simpa only [rank_one, Fintype.card_fin] using h
  have hV : Vᵀ * V = 1 := by simpa using hs.1.2.1
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    change inner ℝ (v i) (v j) = _
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    change (Vᵀ * V) j i = _
    simp only [hV, Matrix.one_apply, eq_comm]
  obtain ⟨hAV, hVD, _⟩ := hs.duality PosDef.one PosDef.one
  have hAV' : A * V = U * diagonal S := by simpa using hAV
  have hAtU : Aᵀ * U = V * diagonal S := by simpa using hVD.symm
  have hnormal : Aᵀ * A * V = V * diagonal (fun k ↦ S k ^ 2) := by
    calc
      _ = Aᵀ * (A * V) := by simp only [Matrix.mul_assoc]
      _ = Aᵀ * (U * diagonal S) := by rw [hAV']
      _ = (Aᵀ * U) * diagonal S := by simp only [Matrix.mul_assoc]
      _ = (V * diagonal S) * diagonal S := by rw [hAtU]
      _ = V * diagonal (fun k ↦ S k ^ 2) := by
        rw [Matrix.mul_assoc, diagonal_mul_diagonal]
        simp only [pow_two]
  have heigen (k : Fin q) : N (v k) = (S k ^ 2) • v k := by
    change T.adjoint (T (v k)) = (S k ^ 2) • v k
    rw [← toEuclideanLin_conjTranspose_eq_adjoint,
      conjTranspose_eq_transpose_of_trivial]
    simp only [T, v, toLpLin_apply]
    ext i
    change (Aᵀ *ᵥ (A *ᵥ V.col k)) i = S k ^ 2 * V i k
    rw [mulVec_mulVec]
    have h := congrArg (fun M : Matrix (Fin p) (Fin q) ℝ ↦ M i k) hnormal
    rw [mul_diagonal, Matrix.mul_apply] at h
    change (∑ x, (Aᵀ * A) i x * V x k) = S k ^ 2 * V i k
    exact h.trans (mul_comm _ _)
  have hN : N.IsSymmetric := by
    simpa only [N] using T.isSymmetric_adjoint_comp_self
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin p)) = p :=
    finrank_euclideanSpace_fin
  let e : Fin p → ℝ := hN.eigenvalues hn
  have he (i : Fin p) : e i = singularSeq A i ^ 2 := by
    simpa only [e, T, singularSeq, N] using (T.sq_singularValues_fin hn i).symm
  have hcount (μ : ℝ) :
      (Finset.univ.filter fun k : Fin q ↦ S k ^ 2 = μ).card ≤
        (Finset.univ.filter fun i : Fin p ↦ e i = μ).card := by
    let I := Finset.univ.filter fun k : Fin q ↦ S k ^ 2 = μ
    let w : I → Module.End.eigenspace N μ := fun k ↦ ⟨v k,
      Module.End.mem_eigenspace_iff.mpr (by
      rw [heigen]
      exact congrArg (· • v k) (Finset.mem_filter.mp k.property).2)⟩
    have hw : LinearIndependent ℝ w := by
      apply LinearIndependent.of_comp (Module.End.eigenspace N μ).subtype
      change LinearIndependent ℝ (fun k : I ↦ v k)
      exact (hv.comp (fun k : I ↦ k.val) Subtype.val_injective).linearIndependent
    have hc := hw.fintype_card_le_finrank
    rw [Fintype.card_coe] at hc
    change I.card ≤ (Finset.univ.filter fun i : Fin p ↦
      hN.eigenvalues hn i = μ).card
    have hcard : (Finset.univ.filter fun i : Fin p ↦ hN.eigenvalues hn i = μ).card =
        Module.finrank ℝ (Module.End.eigenspace N μ) := by
      simpa using hN.card_filter_eigenvalues_eq hn μ
    rw [hcard]
    exact hc
  have hsub : (List.ofFn fun k : Fin q ↦ S k ^ 2).Subperm
      (List.ofFn fun i : Fin p ↦ e i) := by
    rw [List.subperm_iff_count]
    intro μ
    simpa [List.count_eq_countP] using hcount μ
  have hSsq : Antitone (fun k : Fin q ↦ S k ^ 2) := by
    intro i j hij
    exact (sq_le_sq₀ (hs.1.2.2 j) (hs.1.2.2 i)).mpr (hS hij)
  have hesq : Antitone e := by
    intro i j hij
    rw [he, he]
    exact (sq_le_sq₀ (T.singularValues_nonneg j) (T.singularValues_nonneg i)).mpr
      (T.singularValues_antitone hij)
  have hsrt := hSsq.sortedGE_ofFn
  have hesrt := hesq.sortedGE_ofFn
  have hsl : (List.ofFn fun k : Fin q ↦ S k ^ 2).Sublist
      (List.ofFn fun i : Fin p ↦ e i) :=
    List.sublist_of_subperm_of_sortedGE hsub hsrt hesrt
  obtain ⟨f, hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hsl
  have flower : ∀ (k : ℕ) (hk : k < (List.ofFn fun j : Fin q ↦ S j ^ 2).length),
      k ≤ (f ⟨k, hk⟩).val := by
    intro k hk
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hk' : k < (List.ofFn fun j : Fin q ↦ S j ^ 2).length :=
        Nat.lt_of_succ_lt hk
      have hlt : f ⟨k, hk'⟩ < f ⟨k + 1, hk⟩ := f.strictMono (by simp)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hk') hlt)
  have hsqle (k : Fin q) : S k ^ 2 ≤ singularSeq A k ^ 2 := by
    let i : Fin (List.ofFn fun j : Fin q ↦ S j ^ 2).length := ⟨k.val, by simp⟩
    let j : Fin (List.ofFn fun l : Fin p ↦ e l).length := ⟨k.val, by
      simpa only [List.length_ofFn] using k.isLt.trans_le hqp⟩
    calc
      S k ^ 2 = (List.ofFn fun l : Fin q ↦ S l ^ 2).get i := by simp [i]
      _ = (List.ofFn fun l : Fin p ↦ e l).get (f i) := hf i
      _ ≤ (List.ofFn fun l : Fin p ↦ e l).get j :=
        hesrt.antitone_get (Fin.mk_le_mk.mpr (flower k.val (by simp)))
      _ = e (k.castLE hqp) := by
        simp only [List.get_ofFn]
        exact congrArg e (Fin.ext rfl)
      _ = singularSeq A k ^ 2 := he (k.castLE hqp)
  have hres : frobSq (A - U * diagonal S * Vᵀ) = singularTailSq A q := by
    apply le_antisymm
    · calc
        _ ≤ frobSq (A - truncSVD A q) := by
          simpa only [whiten, CFC.sqrt_one, Matrix.one_mul, Matrix.mul_one] using
            transformed_best_fit PosSemidef.one PosSemidef.one hs
              (truncSVD A q) (rank_truncSVD_le A q)
        _ = singularTailSq A q := by
          rw [frobSq_eq_norm_sq, frobenius_sub_truncSVD_sq,
            ← singularTailSq_eq_sum_Ico]
    · exact singularTailSq_le_frobSq_sub A (U * diagonal S * Vᵀ)
        (reconstruction_rank_le U S V)
  have henergy : frobSq (A - U * diagonal S * Vᵀ) = frobSq A - ∑ k, S k ^ 2 := by
    simpa only [weightedFrobSq_eq_frobSq_sqrt PosSemidef.one PosSemidef.one,
      CFC.sqrt_one, Matrix.one_mul, Matrix.mul_one] using
        residual_eq_sub_component_energy isHermitian_one isHermitian_one hs.1 hAV
  have hfull : frobSq A = ∑ j ∈ Finset.range p, singularSeq A j ^ 2 := by
    rw [frobSq_eq_norm_sq]
    simpa [truncSVD, singularSeq] using frobenius_sub_truncSVD_sq A 0
  have hsum : (∑ k, S k ^ 2) = ∑ k : Fin q, singularSeq A k ^ 2 := by
    rw [hres, singularTailSq_eq_sum_Ico, hfull] at henergy
    change (∑ j ∈ Finset.Ico q p, singularSeq A j ^ 2) =
      (∑ j ∈ Finset.range p, singularSeq A j ^ 2) - ∑ k, S k ^ 2 at henergy
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ singularSeq A j ^ 2) q]
    have hsplit := Finset.sum_range_add_sum_Ico (fun j ↦ singularSeq A j ^ 2) hqp
    linarith
  intro k
  have hzero : ∑ j : Fin q, (singularSeq A j ^ 2 - S j ^ 2) = 0 := by
    rw [Finset.sum_sub_distrib, hsum]
    exact sub_self _
  have hterm : singularSeq A k ^ 2 - S k ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ sub_nonneg.mpr (hsqle j))).mp hzero k (Finset.mem_univ k)
  have hsing : 0 ≤ singularSeq A k := T.singularValues_nonneg k
  nlinarith [hs.1.2.2 k]

private theorem IsGMDSolution.prefix_two_identity
    {A : Matrix (Fin n) (Fin p) ℝ} (hs : IsGMDSolution 1 1 A U S V) (hS : Antitone S)
    (htwo : 2 ≤ q) :
    IsGMDSolution 1 1 A (U.submatrix id (Fin.castLE htwo))
      (fun k : Fin 2 ↦ S (Fin.castLE htwo k)) (V.submatrix id (Fin.castLE htwo)) := by
  let U₂ := U.submatrix id (Fin.castLE htwo)
  let V₂ := V.submatrix id (Fin.castLE htwo)
  let S₂ := fun k : Fin 2 ↦ S (Fin.castLE htwo k)
  change IsGMDSolution 1 1 A U₂ S₂ V₂
  have hU₂ : U₂ᵀ * U₂ = 1 := by
    ext i j
    have h := congrArg (fun M : Matrix (Fin q) (Fin q) ℝ ↦
      M (Fin.castLE htwo i) (Fin.castLE htwo j)) (by simpa using hs.1.1)
    simpa only [U₂, Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq,
      Matrix.one_apply, Fin.castLE_inj] using h
  have hV₂ : V₂ᵀ * V₂ = 1 := by
    ext i j
    have h := congrArg (fun M : Matrix (Fin q) (Fin q) ℝ ↦
      M (Fin.castLE htwo i) (Fin.castLE htwo j)) (by simpa using hs.1.2.1)
    simpa only [V₂, Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq,
      Matrix.one_apply, Fin.castLE_inj] using h
  have hf₂ : IsGMDFeasible 1 1 U₂ S₂ V₂ :=
    ⟨by simpa using hU₂, by simpa using hV₂, fun k ↦ hs.1.2.2 (Fin.castLE htwo k)⟩
  have hvals := hs.ordered_values_identity hS
  have hleft : A * V₂ = U₂ * diagonal S₂ := by
    have hAV : A * V = U * diagonal S := by
      simpa using (hs.duality PosDef.one PosDef.one).1
    ext i k
    have h := congrArg (fun M : Matrix (Fin n) (Fin q) ℝ ↦
      M i (Fin.castLE htwo k)) hAV
    rw [mul_diagonal] at h ⊢
    simpa only [V₂, U₂, S₂, Matrix.mul_apply, submatrix_apply, id_eq] using h
  have hfull : weightedFrobSq 1 1 A =
      ∑ j ∈ Finset.range p, singularSeq A j ^ 2 := by
    rw [weightedFrobSq_eq_frobSq_sqrt PosSemidef.one PosSemidef.one]
    simp only [CFC.sqrt_one, Matrix.one_mul, Matrix.mul_one]
    rw [frobSq_eq_norm_sq]
    simpa [truncSVD, singularSeq] using frobenius_sub_truncSVD_sq A 0
  have h2p : 2 ≤ p := htwo.trans (by
    have h := frame_rank_le hs.1.2.1
    simpa only [rank_one, Fintype.card_fin] using h)
  have hres : weightedFrobSq 1 1 (A - U₂ * diagonal S₂ * V₂ᵀ) =
      singularTailSq A 2 := by
    calc
      _ = weightedFrobSq 1 1 A - ∑ k, S₂ k ^ 2 :=
        residual_eq_sub_component_energy isHermitian_one isHermitian_one hf₂
          (by simpa using hleft)
      _ = (∑ j ∈ Finset.range p, singularSeq A j ^ 2) -
          ∑ j ∈ Finset.range 2, singularSeq A j ^ 2 := by
        rw [hfull, ← Fin.sum_univ_eq_sum_range (fun j ↦ singularSeq A j ^ 2) 2]
        congr 1
        apply Finset.sum_congr rfl
        intro k _
        exact congrArg (· ^ 2) (hvals (Fin.castLE htwo k))
      _ = ((∑ j ∈ Finset.range 2, singularSeq A j ^ 2) +
          ∑ j ∈ Finset.Ico 2 p, singularSeq A j ^ 2) -
          ∑ j ∈ Finset.range 2, singularSeq A j ^ 2 := by
        rw [Finset.sum_range_add_sum_Ico _ h2p]
      _ = ∑ j ∈ Finset.Ico 2 p, singularSeq A j ^ 2 := by ring
      _ = singularTailSq A 2 := (singularTailSq_eq_sum_Ico A 2).symm
  apply solution_of_rank_optimal hf₂
  intro M hM
  rw [hres, weightedFrobSq_eq_frobSq_sqrt PosSemidef.one PosSemidef.one]
  simp only [CFC.sqrt_one, Matrix.one_mul, Matrix.mul_one]
  exact singularTailSq_le_frobSq_sub A M hM

/-- For a positive semidefinite sample kernel and identity variable kernel, the nonincreasing
values of every GMD minimizer are the singular values of `√H X`, including repeated values and
zeros beyond its rank. -/
theorem IsGMDSolution.ordered_values (hs : IsGMDSolution H 1 X U S V)
    (hH : H.PosSemidef) (hS : Antitone S) :
    ∀ k, S k = singularSeq (whiten H 1 X) k := by
  let A := whiten H 1 X
  let L := CFC.sqrt H * U
  have hL : Lᵀ * L = 1 := (weighted_gram hH).symm.trans hs.1.1
  have hV : Vᵀ * V = 1 := by simpa using hs.1.2.1
  have hf : IsGMDFeasible 1 1 L S V :=
    ⟨by simpa using hL, by simpa using hV, hs.1.2.2⟩
  have ht : IsGMDSolution 1 1 A L S V := solution_of_rank_optimal hf (by
    intro M hM
    simpa only [weightedFrobSq_eq_frobSq_sqrt PosSemidef.one PosSemidef.one,
      A, L, whiten, CFC.sqrt_one, Matrix.mul_one, Matrix.one_mul,
      transpose_mul, sqrt_transpose, Matrix.mul_assoc] using
        transformed_best_fit hH PosSemidef.one hs M hM)
  exact ht.ordered_values_identity hS

/-- For a positive semidefinite sample kernel and identity variable kernel, the first two columns
of every GMD minimizer with nonincreasing values are themselves a two-component GMD minimizer. -/
theorem IsGMDSolution.prefix_two (hs : IsGMDSolution H 1 X U S V)
    (hH : H.PosSemidef) (hS : Antitone S) (htwo : 2 ≤ q) :
    IsGMDSolution H 1 X (U.submatrix id (Fin.castLE htwo))
      (fun k : Fin 2 ↦ S (Fin.castLE htwo k)) (V.submatrix id (Fin.castLE htwo)) := by
  let A := whiten H 1 X
  let L := CFC.sqrt H * U
  let U₂ := U.submatrix id (Fin.castLE htwo)
  let V₂ := V.submatrix id (Fin.castLE htwo)
  let S₂ := fun k : Fin 2 ↦ S (Fin.castLE htwo k)
  let L₂ := L.submatrix id (Fin.castLE htwo)
  change IsGMDSolution H 1 X U₂ S₂ V₂
  have hL : Lᵀ * L = 1 := (weighted_gram hH).symm.trans hs.1.1
  have hV : Vᵀ * V = 1 := by simpa using hs.1.2.1
  have hf : IsGMDFeasible 1 1 L S V :=
    ⟨by simpa using hL, by simpa using hV, hs.1.2.2⟩
  have ht : IsGMDSolution 1 1 A L S V := solution_of_rank_optimal hf (by
    intro M hM
    simpa only [weightedFrobSq_eq_frobSq_sqrt PosSemidef.one PosSemidef.one,
      A, L, whiten, CFC.sqrt_one, Matrix.mul_one, Matrix.one_mul,
      transpose_mul, sqrt_transpose, Matrix.mul_assoc] using
        transformed_best_fit hH PosSemidef.one hs M hM)
  have ht₂ : IsGMDSolution 1 1 A L₂ S₂ V₂ := by
    simpa only [L₂, S₂, V₂] using ht.prefix_two_identity hS htwo
  have hL₂ : L₂ = CFC.sqrt H * U₂ := by
    ext i k
    simp only [L₂, L, U₂, submatrix_apply, id_eq, Matrix.mul_apply]
  have hf₂ : IsGMDFeasible H 1 U₂ S₂ V₂ := by
    refine ⟨?_, ?_, ht₂.1.2.2⟩
    · rw [weighted_gram hH, ← hL₂]
      simpa using ht₂.1.1
    · simpa using ht₂.1.2.1
  refine ⟨hf₂, fun U' S' V' hf' ↦ ?_⟩
  let L' := CFC.sqrt H * U'
  have hfL' : IsGMDFeasible 1 1 L' S' V' := by
    refine ⟨?_, ?_, hf'.2.2⟩
    · simpa only [L', Matrix.mul_one] using (weighted_gram hH).symm.trans hf'.1
    · simpa using hf'.2.1
  have hopt := ht₂.2 L' S' V' hfL'
  rw [weightedFrobSq_eq_frobSq_sqrt PosSemidef.one PosSemidef.one,
    weightedFrobSq_eq_frobSq_sqrt PosSemidef.one PosSemidef.one] at hopt
  simp only [CFC.sqrt_one, Matrix.one_mul, Matrix.mul_one] at hopt
  rw [weightedFrobSq_eq_frobSq_sqrt hH PosSemidef.one,
    weightedFrobSq_eq_frobSq_sqrt hH PosSemidef.one]
  simp only [CFC.sqrt_one, Matrix.mul_one, Matrix.mul_sub]
  simpa only [A, whiten, CFC.sqrt_one, Matrix.mul_one, hL₂, L', Matrix.mul_assoc] using hopt

/-- For a positive semidefinite sample kernel and identity variable kernel, the weighted energy
captured by the first two columns of an ordered GMD minimizer is the sum of the squares of their
two values. -/
theorem IsGMDSolution.prefix_two_energy (hs : IsGMDSolution H 1 X U S V)
    (hH : H.PosSemidef) (hS : Antitone S) (htwo : 2 ≤ q) :
    let U₂ := U.submatrix id (Fin.castLE htwo)
    let V₂ := V.submatrix id (Fin.castLE htwo)
    let S₂ := fun k : Fin 2 ↦ S (Fin.castLE htwo k)
    weightedFrobSq H 1 X =
      weightedFrobSq H 1 (X - U₂ * diagonal S₂ * V₂ᵀ) + ∑ k, S₂ k ^ 2 := by
  let A := whiten H 1 X
  let U₂ := U.submatrix id (Fin.castLE htwo)
  let V₂ := V.submatrix id (Fin.castLE htwo)
  let S₂ := fun k : Fin 2 ↦ S (Fin.castLE htwo k)
  let Y := U₂ * diagonal S₂ * V₂ᵀ
  change weightedFrobSq H 1 X = weightedFrobSq H 1 (X - Y) + ∑ k, S₂ k ^ 2
  have hs₂ : IsGMDSolution H 1 X U₂ S₂ V₂ := hs.prefix_two hH hS htwo
  have h2H : 2 ≤ H.rank := htwo.trans (frame_rank_le hs.1.1)
  have h2p : 2 ≤ p := htwo.trans (by
    have h := frame_rank_le hs.1.2.1
    simpa only [rank_one, Fintype.card_fin] using h)
  have h2R : 2 ≤ (1 : Matrix (Fin p) (Fin p) ℝ).rank := by
    simpa only [rank_one, Fintype.card_fin] using h2p
  obtain ⟨U', S', V', hs', _, _, htail', _⟩ :=
    exists_gmd_of_le_rank hH PosSemidef.one h2H h2R X
  have hle := hs₂.2 U' S' V' hs'.1
  have hge := hs'.2 U₂ S₂ V₂ hs₂.1
  have htail : weightedFrobSq H 1 (X - Y) = singularTailSq A 2 := by
    apply le_antisymm
    · exact hle.trans_eq htail'
    · rw [← htail']
      exact hge
  have hfull : weightedFrobSq H 1 X =
      ∑ j ∈ Finset.range p, singularSeq A j ^ 2 := by
    rw [weightedFrobSq_eq_frobSq_sqrt hH PosSemidef.one]
    simp only [CFC.sqrt_one, Matrix.mul_one]
    rw [show CFC.sqrt H * X = A by simp only [A, whiten, CFC.sqrt_one, Matrix.mul_one]]
    rw [frobSq_eq_norm_sq]
    simpa [truncSVD, singularSeq] using frobenius_sub_truncSVD_sq A 0
  have hvals : ∀ k, S k = singularSeq A k := by
    simpa only [A] using hs.ordered_values hH hS
  rw [htail, hfull, singularTailSq_eq_sum_Ico]
  change (∑ j ∈ Finset.range p, singularSeq A j ^ 2) =
    (∑ j ∈ Finset.Ico 2 p, singularSeq A j ^ 2) + ∑ k, S₂ k ^ 2
  have hsplit := Finset.sum_range_add_sum_Ico (fun j ↦ singularSeq A j ^ 2) h2p
  have hprefix : (∑ k, S₂ k ^ 2) = ∑ j ∈ Finset.range 2, singularSeq A j ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ singularSeq A j ^ 2) 2]
    apply Finset.sum_congr rfl
    intro k _
    exact congrArg (· ^ 2) (hvals (Fin.castLE htwo k))
  rw [hprefix, add_comm]
  exact hsplit.symm

variable {U₀ : Matrix (Fin n) (Fin q) ℝ} {V₀ : Matrix (Fin p) (Fin q) ℝ}
variable {d : Fin q → ℝ}

private theorem frame_coefficients (hV₀ : V₀ᵀ * R * V₀ = 1)
    (he : U * diagonal S * Vᵀ = U₀ * diagonal d * V₀ᵀ) :
    U * (diagonal S * (Vᵀ * R * V₀)) = U₀ * diagonal d := by
  have h := congrArg (fun M ↦ M * R * V₀) he
  simpa only [Matrix.mul_assoc, ← Matrix.mul_assoc V₀ᵀ R, hV₀, Matrix.mul_one] using h

private theorem frame_coordinates {T : Matrix (Fin q) (Fin q) ℝ}
    (hU : Uᵀ * H * U = 1) (he : U * (diagonal S * T) = U₀ * diagonal d) :
    diagonal S * T = (Uᵀ * H * U₀) * diagonal d := by
  have h := congrArg (fun M ↦ Uᵀ * H * M) he
  simpa only [← Matrix.mul_assoc (Uᵀ * H), hU, Matrix.one_mul] using h

private theorem overlap_commutes {T W : Matrix (Fin q) (Fin q) ℝ}
    (hs : ∀ i, 0 ≤ S i) (hd : ∀ j, 0 < d j)
    (ht : diagonal S * T = W * diagonal d) (hw : diagonal S * W = T * diagonal d) :
    T = W := by
  ext i j
  have h₁ := congrFun (congrFun ht i) j
  have h₂ := congrFun (congrFun hw i) j
  simp only [diagonal_mul, mul_diagonal] at h₁ h₂
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (S i + d j) * (T i j - W i j) = 0 by
    linear_combination h₁ - h₂)).resolve_left (by linarith [hs i, hd j])

private theorem cancel_pos_diagonal {F G : Matrix (Fin n) (Fin q) ℝ}
    (hd : ∀ j, 0 < d j) (h : F * diagonal d = G * diagonal d) : F = G := by
  ext i j
  exact mul_right_cancel₀ (hd j).ne' (by simpa only [mul_diagonal] using congrFun (congrFun h i) j)

private theorem exists_frame_overlap (hf : IsGMDFeasible H R U S V)
    (hf₀ : IsGMDFeasible H R U₀ d V₀) (hd : ∀ j, 0 < d j)
    (he : U * diagonal S * Vᵀ = U₀ * diagonal d * V₀ᵀ) :
    ∃ T : Matrix (Fin q) (Fin q) ℝ, Tᵀ * T = 1 ∧ diagonal S * T = T * diagonal d ∧
      U * T = U₀ ∧ V * T = V₀ := by
  let T := Vᵀ * R * V₀
  let W := Uᵀ * H * U₀
  have hL : U * (diagonal S * T) = U₀ * diagonal d := frame_coefficients hf₀.2.1 he
  have he' : V * diagonal S * Uᵀ = V₀ * diagonal d * U₀ᵀ := by
    simpa only [transpose_mul, diagonal_transpose, transpose_transpose, Matrix.mul_assoc]
      using congrArg transpose he
  have hR' : V * (diagonal S * W) = V₀ * diagonal d := frame_coefficients hf₀.1 he'
  have h₁ : diagonal S * T = W * diagonal d := frame_coordinates hf.1 hL
  have h₂ : diagonal S * W = T * diagonal d := frame_coordinates hf.2.1 hR'
  have hTW := overlap_commutes hf.2.2 hd h₁ h₂
  rw [← hTW] at h₁ hR'
  have hU : U * T = U₀ := cancel_pos_diagonal hd (by rwa [Matrix.mul_assoc, ← h₁])
  have hV : V * T = V₀ := cancel_pos_diagonal hd (by rwa [Matrix.mul_assoc, ← h₁])
  refine ⟨T, ?_, h₁, hU, hV⟩
  have h := hf₀.2.1
  rw [← hV, transpose_mul] at h
  calc
    Tᵀ * T = Tᵀ * (Vᵀ * R * V) * T := by rw [hf.2.1, Matrix.mul_one]
    _ = Tᵀ * Vᵀ * R * (V * T) := by simp only [Matrix.mul_assoc]
    _ = 1 := h

private theorem matching_columns {T : Matrix (Fin q) (Fin q) ℝ} (hT : Tᵀ * T = 1)
    (hcomm : diagonal S * T = T * diagonal d) (hd : Function.Injective d) :
    ∃ π : Equiv.Perm (Fin q), ∀ j, S (π j) = d j ∧ (T (π j) j = 1 ∨ T (π j) j = -1) ∧
      ∀ i, i ≠ π j → T i j = 0 := by
  classical
  have support (i j : Fin q) (hij : T i j ≠ 0) : S i = d j := by
    apply mul_right_cancel₀ hij
    simpa only [diagonal_mul, mul_diagonal, mul_comm (T i j)] using congrFun (congrFun hcomm i) j
  have nonempty (j : Fin q) : ∃ i, T i j ≠ 0 := by
    by_contra! hz
    have h := congrFun (congrFun hT j) j
    simp [Matrix.mul_apply, hz] at h
  choose f hf using nonempty
  have hinj : Function.Injective f := by
    intro j k e
    apply hd
    rw [← support _ _ (hf j), ← support _ _ (hf k), e]
  let π := Equiv.ofBijective f ⟨hinj, Finite.surjective_of_injective hinj⟩
  refine ⟨π, fun j ↦ ?_⟩
  have off (i : Fin q) (hne : i ≠ π j) : T i j = 0 := by
    by_contra h
    obtain ⟨k, rfl⟩ := π.surjective i
    exact hne (congrArg π (hd ((support _ _ (hf k)).symm.trans (support _ _ h))))
  refine ⟨support _ _ (hf j), ?_, off⟩
  apply sq_eq_one_iff.mp
  have h := congrFun (congrFun hT j) j
  rw [Matrix.mul_apply, Finset.sum_eq_single (π j)] at h
  · simpa only [transpose_apply, Matrix.one_apply_eq, pow_two] using h
  · intro i _ hi; simp [off i hi]
  · simp

private theorem signed_column {F F₀ : Matrix (Fin n) (Fin q) ℝ} {T : Matrix (Fin q) (Fin q) ℝ}
    (hF : F * T = F₀) {i j : Fin q} (hij : T i j = 1 ∨ T i j = -1)
    (hoff : ∀ l, l ≠ i → T l j = 0) (k : Fin n) : F k i = T i j * F₀ k j := by
  rw [← hF, Matrix.mul_apply, Finset.sum_eq_single i]
  · rcases hij with h | h <;> simp [h]
  · intro l _ hl; simp [hoff l hl]
  · simp

private theorem whiten_injective (hH : H.PosDef) (hR : R.PosDef) :
    Function.Injective (whiten H R) := by
  have unit {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ} (hb : B.PosDef) : IsUnit (CFC.sqrt B).det :=
    (isUnit_iff_isUnit_det _).mp ((CFC.isUnit_sqrt_iff _ hb.posSemidef.nonneg).mpr hb.isUnit)
  intro A B h
  change CFC.sqrt H * A * CFC.sqrt R = CFC.sqrt H * B * CFC.sqrt R at h
  have h' := congrArg (· * (CFC.sqrt R)⁻¹) h
  simp only [mul_nonsing_inv_cancel_right _ _ (unit hR)] at h'
  have hh := congrArg ((CFC.sqrt H)⁻¹ * ·) h'
  simpa only [nonsing_inv_mul_cancel_left _ _ (unit hH)] using hh

private theorem reconstruction_eq_canonical (hs : IsGMDSolution H R X U S V)
    (hH : H.PosDef) (hR : R.PosDef) (hq : q ≤ (whiten H R X).rank)
    (hgap : ∀ i < q, singularSeq (whiten H R X) q < singularSeq (whiten H R X) i) :
    U * diagonal S * Vᵀ = canonicalLeft H R X hq *
      diagonal (fun j : Fin q ↦ singularSeq (whiten H R X) j) * (canonicalRight H R X hq)ᵀ := by
  apply whiten_injective hH hR
  rw [whiten_canonical hq]
  let A := whiten H R X
  have hB : whiten H R (U * diagonal S * Vᵀ) =
      (CFC.sqrt H * U) * diagonal S * (CFC.sqrt R * V)ᵀ := by
    simp only [whiten, transpose_mul, sqrt_transpose, Matrix.mul_assoc]
  rw [hB]
  apply eq_truncSVD_of_frobenius_sub_sq_le A hgap (reconstruction_rank_le _ _ _)
  have h := transformed_best_fit hH.posSemidef hR.posSemidef hs
    (truncSVD A q) (rank_truncSVD_le _ _)
  change frobSq (A - _) ≤ frobSq (A - truncSVD A q) at h
  simpa only [frobSq_eq_norm_sq, frobenius_sub_truncSVD_sq] using h

private theorem cutoff_gap {A : Matrix (Fin n) (Fin p) ℝ} (hq : q ≤ A.rank)
    (hd : Function.Injective (fun j : Fin A.rank ↦ singularSeq A j)) :
    ∀ i < q, singularSeq A q < singularSeq A i := by
  intro i hi
  rcases hq.lt_or_eq with h | rfl
  · apply lt_of_le_of_ne ((toEuclideanLin A).singularValues_antitone hi.le)
    intro he
    exact hi.ne' (congrArg Fin.val (hd (a₁ := ⟨q, h⟩) (a₂ := ⟨i, hi.trans h⟩) he))
  · change (toEuclideanLin A).singularValues A.rank < _
    rw [component_zero _ le_rfl]
    exact component_pos (q := A.rank) le_rfl (⟨i, hi⟩ : Fin A.rank)

/-- **Uniqueness of GMD factors.** For positive definite `H,R`, let `A = √H X √R` and suppose
`q ≤ rank X` and the nonzero singular values of `A` are distinct. For every minimizing triple
`(U,S,V)` there is a permutation of the components taking the first `q` singular values of `A`
(in decreasing order) to their slots in `S`. Each corresponding pair of columns of `U,V` equals
its canonical pair multiplied by the same sign. No ordering of `S` is assumed.

Source: Allen, Grosenick and Taylor, *A Generalized Least-Square Matrix Decomposition*,
JASA 109 (2014), Corollary 4, p. 148, doi:10.1080/01621459.2013.852978. -/
theorem IsGMDSolution.exists_signed_permutation (hs : IsGMDSolution H R X U S V)
    (hH : H.PosDef) (hR : R.PosDef) (hq : q ≤ X.rank)
    (hd : Function.Injective (fun j : Fin (whiten H R X).rank ↦ singularSeq (whiten H R X) j)) :
    let hq' : q ≤ (whiten H R X).rank := (rank_whiten_of_posDef hH hR X).symm ▸ hq
    ∃ (π : Equiv.Perm (Fin q)) (ε : Fin q → ℝ), ∀ j,
      (ε j = 1 ∨ ε j = -1) ∧ S (π j) = singularSeq (whiten H R X) j ∧
      U.col (π j) = ε j • (canonicalLeft H R X hq').col j ∧
      V.col (π j) = ε j • (canonicalRight H R X hq').col j := by
  intro hq'
  let d (j : Fin q) := singularSeq (whiten H R X) j
  have hinj : Function.Injective d := by
    intro j k e
    exact Fin.castLE_injective hq' (hd (a₁ := j.castLE hq') (a₂ := k.castLE hq') e)
  obtain ⟨T, hT, ht, hU, hV⟩ := exists_frame_overlap hs.1
    (canonical_solution hH.posSemidef hR.posSemidef hq').1 (component_pos hq')
    (reconstruction_eq_canonical hs hH hR hq' (cutoff_gap hq' hd))
  obtain ⟨π, hm⟩ := matching_columns hT ht hinj
  refine ⟨π, fun j ↦ T (π j) j, fun j ↦ ?_⟩
  obtain ⟨hv, hsign, hoff⟩ := hm j
  exact ⟨hsign, hv, funext (signed_column hU hsign hoff), funext (signed_column hV hsign hoff)⟩

end Matrix.GeneralizedMatrixDecomposition

namespace WantedExt.Biology.GeneralizedMatrixDecompositionWanted

open Matrix Matrix.GeneralizedMatrixDecomposition
open scoped MatrixOrder

variable {n p q : ℕ}

/-- The matrix `U diag(s) Vᵀ` of factors `U`, `V` and diagonal entries `s`. -/
@[expose]
noncomputable def reconstruction (U : Matrix (Fin n) (Fin q) ℝ)
    (V : Matrix (Fin p) (Fin q) ℝ) (s : Fin q → ℝ) : Matrix (Fin n) (Fin p) ℝ :=
  U * diagonal s * Vᵀ

/-- `(U₀, V₀, s)` are leading singular triplets of `A`: `U₀ᵀ U₀ = I`, `V₀ᵀ V₀ = I`,
`A V₀ = U₀ diag(s)`, `Aᵀ U₀ = V₀ diag(s)`, and `s m` is the `m`-th singular value of `A`, indexed
from zero. -/
@[expose]
noncomputable def LeadingTriplets (A : Matrix (Fin n) (Fin p) ℝ)
    (U₀ : Matrix (Fin n) (Fin q) ℝ) (V₀ : Matrix (Fin p) (Fin q) ℝ)
    (s : Fin q → ℝ) : Prop :=
  U₀ᵀ * U₀ = 1 ∧ V₀ᵀ * V₀ = 1 ∧
    A * V₀ = U₀ * diagonal s ∧ Aᵀ * U₀ = V₀ * diagonal s ∧
    ∀ m, s m = (Matrix.toEuclideanLin A).singularValues m.val

/-- The positive singular values of `A` are pairwise distinct: two indices with the same positive
singular value are equal. -/
@[expose]
noncomputable def DistinctPositiveSingularValues (A : Matrix (Fin n) (Fin p) ℝ) : Prop :=
  ∀ a b : ℕ, 0 < (Matrix.toEuclideanLin A).singularValues a →
    0 < (Matrix.toEuclideanLin A).singularValues b →
    (Matrix.toEuclideanLin A).singularValues a =
      (Matrix.toEuclideanLin A).singularValues b → a = b

/-- Factor triples `(U, V, s)` and `(U', V', s')` are equivalent when one permutation `π` of the
components and signs `ε m = ±1` give `U' i m = ε m * U i (π m)`, `V' j m = ε m * V j (π m)` and
`s' m = s (π m)`. -/
@[expose]
def EquivalentComponents (U : Matrix (Fin n) (Fin q) ℝ)
    (V : Matrix (Fin p) (Fin q) ℝ) (s : Fin q → ℝ)
    (U' : Matrix (Fin n) (Fin q) ℝ) (V' : Matrix (Fin p) (Fin q) ℝ)
    (s' : Fin q → ℝ) : Prop :=
  ∃ (π : Equiv.Perm (Fin q)) (ε : Fin q → ℝ),
    (∀ m, ε m = 1 ∨ ε m = -1) ∧
    (∀ i m, U' i m = ε m * U i (π m)) ∧
    (∀ j m, V' j m = ε m * V j (π m)) ∧
    ∀ m, s' m = s (π m)

/-- The biplot projection onto components `a` and `b`: `x ↦ (∑ⱼ xⱼ V j a, ∑ⱼ xⱼ V j b)`, used for
both observed and new samples. -/
@[expose]
noncomputable def biplotProjection (V : Matrix (Fin p) (Fin q) ℝ)
    (a b : Fin q) (x : Fin p → ℝ) : ℝ × ℝ :=
  (∑ j, x j * V j a, ∑ j, x j * V j b)

/-- The centering matrix `J = I_n − (1/n) 𝟙𝟙ᵀ` on sample indices. -/
@[expose]
noncomputable def centeringMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - Matrix.of (fun _ _ => (n : ℝ)⁻¹)

/-- The sample similarity kernel `−½ J D J` of squared dissimilarities `D`, with `J` the centering
matrix. -/
@[expose]
noncomputable def distanceKernel (D : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (- (1 / 2 : ℝ)) • (centeringMatrix n * D * centeringMatrix n)

/-- The squared Euclidean distances between rows of `X`: entry `(i, k)` is `∑ⱼ (X i j − X k j)²`. -/
@[expose]
noncomputable def squaredRowDistances (X : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun i k => ∑ j, (X i j - X k j) ^ 2)

end WantedExt.Biology.GeneralizedMatrixDecompositionWanted

namespace Matrix.GeneralizedMatrixDecomposition

open EckartYoungFrobenius
open WantedExt.Biology.GeneralizedMatrixDecompositionWanted
open scoped MatrixOrder

variable {n p q : ℕ}
variable {H : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin p) (Fin p) ℝ}
variable {X : Matrix (Fin n) (Fin p) ℝ}

/-- If `H,R` are positive definite, `q ≤ rank X`, and the positive singular values of
`√H X √R` are distinct, then lifted leading singular triplets give the same factors as every
other GMD minimizer, up to permutation and common signs. -/
theorem leading_triplets_equivalent (hH : H.PosDef) (hR : R.PosDef)
    (hqX : q ≤ X.rank) {P : Matrix (Fin n) (Fin q) ℝ}
    {Q : Matrix (Fin p) (Fin q) ℝ} {s : Fin q → ℝ}
    (ht : LeadingTriplets (whiten H R X) P Q s)
    (hdist : DistinctPositiveSingularValues (whiten H R X)) :
    let U := (CFC.sqrt H)⁻¹ * P
    let V := (CFC.sqrt R)⁻¹ * Q
    ∀ (U' : Matrix (Fin n) (Fin q) ℝ) (V' : Matrix (Fin p) (Fin q) ℝ)
      (s' : Fin q → ℝ), IsGMDSolution H R X U' s' V' →
      EquivalentComponents U V s U' V' s' := by
  let A := whiten H R X
  let U := (CFC.sqrt H)⁻¹ * P
  let V := (CFC.sqrt R)⁻¹ * Q
  change ∀ (U' : Matrix (Fin n) (Fin q) ℝ) (V' : Matrix (Fin p) (Fin q) ℝ)
    (s' : Fin q → ℝ), IsGMDSolution H R X U' s' V' →
      EquivalentComponents U V s U' V' s'
  have hqA : q ≤ A.rank := by
    change q ≤ (whiten H R X).rank
    rw [rank_whiten_of_posDef hH hR]
    exact hqX
  have hsol : IsGMDSolution H R X U s V :=
    (leading_triplets_solution hH hR hqA ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.2).1
  have hpos (j : Fin A.rank) : 0 < singularSeq A j := component_pos le_rfl j
  have hdist' : Function.Injective (fun j : Fin A.rank ↦ singularSeq A j) := by
    intro a b hab
    apply Fin.ext
    exact hdist a.val b.val (hpos a) (hpos b) hab
  obtain ⟨π₀, ε₀, h₀⟩ := hsol.exists_signed_permutation hH hR hqX hdist'
  have hπ₀ (j : Fin q) : π₀ j = j := by
    apply Fin.castLE_injective hqA
    apply hdist'
    calc
      singularSeq A (Fin.castLE hqA (π₀ j)) = s (π₀ j) := by
        symm
        change s (π₀ j) = singularSeq A (π₀ j).val
        exact ht.2.2.2.2 (π₀ j)
      _ = singularSeq A j := (h₀ j).2.1
      _ = singularSeq A (Fin.castLE hqA j) := rfl
  intro U' V' s' hsol'
  obtain ⟨π₁, ε₁, h₁⟩ := hsol'.exists_signed_permutation hH hR hqX hdist'
  refine ⟨π₁.symm, fun k ↦ ε₁ (π₁.symm k) * ε₀ (π₁.symm k), ?_, ?_, ?_, ?_⟩
  · intro k
    rcases (h₁ (π₁.symm k)).1 with h₁e | h₁e <;>
      rcases (h₀ (π₁.symm k)).1 with h₀e | h₀e <;> simp [h₁e, h₀e]
  · intro i k
    let j := π₁.symm k
    have hk : π₁ j = k := π₁.apply_symm_apply k
    have hu₀ := congrFun (h₀ j).2.2.1 i
    rw [hπ₀ j] at hu₀
    have hu₁ := congrFun (h₁ j).2.2.1 i
    rw [hk] at hu₁
    change U' i k = (ε₁ j * ε₀ j) * U i j
    rcases (h₁ j).1 with h₁e | h₁e <;> rcases (h₀ j).1 with h₀e | h₀e <;>
      simp_all
  · intro i k
    let j := π₁.symm k
    have hk : π₁ j = k := π₁.apply_symm_apply k
    have hv₀ := congrFun (h₀ j).2.2.2 i
    rw [hπ₀ j] at hv₀
    have hv₁ := congrFun (h₁ j).2.2.2 i
    rw [hk] at hv₁
    change V' i k = (ε₁ j * ε₀ j) * V i j
    rcases (h₁ j).1 with h₁e | h₁e <;> rcases (h₀ j).1 with h₀e | h₀e <;>
      simp_all
  · intro k
    let j := π₁.symm k
    have hk : π₁ j = k := π₁.apply_symm_apply k
    calc
      s' k = s' (π₁ j) := by rw [hk]
      _ = singularSeq A j := (h₁ j).2.1
      _ = s j := (ht.2.2.2.2 j).symm

end Matrix.GeneralizedMatrixDecomposition

namespace WantedExt.Biology.GeneralizedMatrixDecompositionWanted

open Matrix Matrix.GeneralizedMatrixDecomposition
open scoped MatrixOrder

/-- Generalized matrix decomposition of a column-centered real matrix of rank `K`.
For positive definite sample and variable kernels, the leading `q ≤ K` singular triplets
of `H^{1/2} X R^{1/2}` give a global constrained minimizer after multiplication by
`H^{-1/2}` and `R^{-1/2}`. Distinct positive singular values make every minimizer equivalent
under component permutations and common signs. Identity kernels give truncated SVD.
For positive semidefinite `H` and `R = I`, every GMD solution with nonincreasing values
has a two-component GMD solution given by its first two columns when `2 ≤ q`.
These columns define the sample, variable, and new-sample biplot, with explained variability
measured by the decrease in weighted squared loss. Total-energy and variable-share identities
hold for every exact reconstruction with `Uᵀ H U = I` and `Vᵀ V = I`.
Statistical fractions require positive total energy. Semidefinite kernels alone carry
no assertion of feasibility or existence. Double-centered squared Euclidean row distances
recover the sample Gram matrix.

Sources: Y. Wang, T. W. Randolph, A. Shojaie, J. Ma, "The generalized matrix decomposition
biplot and its application to microbiome data", mSystems 4:e00504-19 (2019), Materials
and Methods, Equation 3 and Proposition 1, and Discussion,
https://doi.org/10.1128/mSystems.00504-19;
G. I. Allen, L. Grosenick, J. Taylor, "A generalized least-square matrix decomposition",
Journal of the American Statistical Association 109(505) (2014), 145–159,
Section 2.2, problem (4), and Section 2.3, Theorem 1 and Corollary 4,
https://doi.org/10.1080/01621459.2013.852978. -/
theorem generalizedMatrixDecomposition_biplot
    (n p K q : ℕ) (X : Matrix (Fin n) (Fin p) ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (hcenter : ∀ j, ∑ i, X i j = 0) (hrank : X.rank = K) (hq : q ≤ K)
    (hH : H.PosSemidef) (hR : R.PosSemidef) :
    distanceKernel (squaredRowDistances X) = X * Xᵀ ∧
    (∀ A : Matrix (Fin n) (Fin p) ℝ, 0 ≤ weightedFrobSq H R A) ∧
    (H.PosDef → R.PosDef →
      let A := CFC.sqrt H * X * CFC.sqrt R
      (∃ (U₀ : Matrix (Fin n) (Fin q) ℝ) (V₀ : Matrix (Fin p) (Fin q) ℝ)
          (s : Fin q → ℝ), LeadingTriplets A U₀ V₀ s) ∧
      ∀ (U₀ : Matrix (Fin n) (Fin q) ℝ) (V₀ : Matrix (Fin p) (Fin q) ℝ)
        (s : Fin q → ℝ), LeadingTriplets A U₀ V₀ s →
        let U := (CFC.sqrt H)⁻¹ * U₀
        let V := (CFC.sqrt R)⁻¹ * V₀
        IsGMDSolution H R X U s V ∧
        weightedFrobSq H R (reconstruction U V s) = ∑ m, s m ^ 2 ∧
        weightedFrobSq H R X =
          weightedFrobSq H R (X - reconstruction U V s) + ∑ m, s m ^ 2 ∧
        (DistinctPositiveSingularValues A →
          ∀ (U' : Matrix (Fin n) (Fin q) ℝ) (V' : Matrix (Fin p) (Fin q) ℝ)
            (s' : Fin q → ℝ), IsGMDSolution H R X U' s' V' →
            EquivalentComponents U V s U' V' s') ∧
        (H = 1 → R = 1 → IsGMDSolution 1 1 X U₀ s V₀)) ∧
    (∀ (U : Matrix (Fin n) (Fin q) ℝ) (V : Matrix (Fin p) (Fin q) ℝ)
        (s : Fin q → ℝ), IsGMDSolution H 1 X U s V → Antitone s →
      (∑ m, s m ^ 2) = ∑ j, ∑ m, V j m ^ 2 * s m ^ 2 ∧
      ∀ htwo : 2 ≤ q,
        let a := Fin.castLE htwo (0 : Fin 2)
        let b := Fin.castLE htwo (1 : Fin 2)
        let U₂ := U.submatrix id (Fin.castLE htwo)
        let V₂ := V.submatrix id (Fin.castLE htwo)
        let s₂ := fun m : Fin 2 => s (Fin.castLE htwo m)
        (∀ i, biplotProjection V a b (X i) = ((X * V) i a, (X * V) i b)) ∧
        (∀ j, biplotProjection V a b (Pi.single j 1) = (V j a, V j b)) ∧
        (∀ x : Fin p → ℝ, biplotProjection V a b x =
          (∑ j, x j * V j a, ∑ j, x j * V j b)) ∧
        IsGMDSolution H 1 X U₂ s₂ V₂ ∧
        (0 < weightedFrobSq H 1 X →
          (weightedFrobSq H 1 X -
              weightedFrobSq H 1 (X - reconstruction U₂ V₂ s₂)) /
              weightedFrobSq H 1 X =
            (s a ^ 2 + s b ^ 2) / (X * Xᵀ * H).trace ∧
          0 ≤ (s a ^ 2 + s b ^ 2) / (X * Xᵀ * H).trace ∧
          (s a ^ 2 + s b ^ 2) / (X * Xᵀ * H).trace ≤ 1)) ∧
    (∀ (U : Matrix (Fin n) (Fin q) ℝ) (V : Matrix (Fin p) (Fin q) ℝ)
        (s : Fin q → ℝ), X = reconstruction U V s →
      Uᵀ * H * U = 1 → Vᵀ * V = 1 →
      weightedFrobSq H 1 X = ∑ m, s m ^ 2 ∧
      weightedFrobSq H 1 X = ∑ j, ∑ m, V j m ^ 2 * s m ^ 2 ∧
      (0 < weightedFrobSq H 1 X →
        (∀ j, 0 ≤ (∑ m, V j m ^ 2 * s m ^ 2) / weightedFrobSq H 1 X) ∧
        (∑ j, (∑ m, V j m ^ 2 * s m ^ 2) / weightedFrobSq H 1 X) = 1)) := by
  have hcenterMatrix : centeringMatrix n = Matrix.centering (Fin n) := by
    ext i j
    simp [centeringMatrix, Matrix.centering, Matrix.one_apply]
  have hdist : distanceKernel (squaredRowDistances X) = X * Xᵀ := by
    rw [distanceKernel, hcenterMatrix]
    exact Matrix.double_center_sqEuclideanDist_of_centered hcenter
  refine ⟨hdist, fun A ↦ weightedFrobSq_nonneg hH hR A, ?_, ?_, ?_⟩
  · intro hHp hRp
    let A := CFC.sqrt H * X * CFC.sqrt R
    change (∃ (P : Matrix (Fin n) (Fin q) ℝ) (Q : Matrix (Fin p) (Fin q) ℝ)
      (s : Fin q → ℝ), LeadingTriplets A P Q s) ∧ _
    have hqX : q ≤ X.rank := hrank.ge.trans' hq
    have hqA : q ≤ A.rank := by
      change q ≤ (whiten H R X).rank
      rw [rank_whiten_of_posDef hHp hRp]
      exact hqX
    constructor
    · obtain ⟨P, Q, s, hP, hQ, hAQ, hAtP, hs⟩ := exists_leading_triplets A hqA
      exact ⟨P, Q, s, hP, hQ, hAQ, hAtP, hs⟩
    · intro P Q s ht
      let U := (CFC.sqrt H)⁻¹ * P
      let V := (CFC.sqrt R)⁻¹ * Q
      change IsGMDSolution H R X U s V ∧
        weightedFrobSq H R (reconstruction U V s) = ∑ m, s m ^ 2 ∧
        weightedFrobSq H R X =
          weightedFrobSq H R (X - reconstruction U V s) + ∑ m, s m ^ 2 ∧
        (DistinctPositiveSingularValues A →
          ∀ (U' : Matrix (Fin n) (Fin q) ℝ) (V' : Matrix (Fin p) (Fin q) ℝ)
            (s' : Fin q → ℝ), IsGMDSolution H R X U' s' V' →
            EquivalentComponents U V s U' V' s') ∧
        (H = 1 → R = 1 → IsGMDSolution 1 1 X P s Q)
      have hm := leading_triplets_solution hHp hRp hqA ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.2
      refine ⟨hm.1, by simpa only [reconstruction] using hm.2.1,
        by simpa only [reconstruction] using hm.2.2, ?_, ?_⟩
      · exact fun hd ↦ leading_triplets_equivalent hHp hRp hqX ht hd
      · intro hHi hRi
        subst H
        subst R
        have hqI : q ≤ (whiten 1 1 X).rank := by
          simpa [whiten, CFC.sqrt_one] using hqX
        have hi := leading_triplets_solution PosDef.one PosDef.one hqI
          ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.2
        simpa [whiten, CFC.sqrt_one] using hi.1
  · intro U V s hs hanti
    refine ⟨sum_variable_energies (by simpa using hs.1.2.1) s, ?_⟩
    intro htwo
    let a := Fin.castLE htwo (0 : Fin 2)
    let b := Fin.castLE htwo (1 : Fin 2)
    let U₂ := U.submatrix id (Fin.castLE htwo)
    let V₂ := V.submatrix id (Fin.castLE htwo)
    let s₂ := fun m : Fin 2 ↦ s (Fin.castLE htwo m)
    change (∀ i, biplotProjection V a b (X i) = ((X * V) i a, (X * V) i b)) ∧
      (∀ j, biplotProjection V a b (Pi.single j 1) = (V j a, V j b)) ∧
      (∀ x : Fin p → ℝ, biplotProjection V a b x =
        (∑ j, x j * V j a, ∑ j, x j * V j b)) ∧
      IsGMDSolution H 1 X U₂ s₂ V₂ ∧ _
    refine ⟨fun _ ↦ rfl, ?_, fun _ ↦ rfl,
      by simpa only [U₂, V₂, s₂] using hs.prefix_two hH hanti htwo, ?_⟩
    · intro j
      simp only [biplotProjection, Prod.mk.injEq]
      constructor
      · calc
          _ = (Pi.single j 1 : Fin p → ℝ) j * V j a :=
            Fintype.sum_eq_single j fun x hx ↦ by simp [hx]
          _ = V j a := by simp
      · calc
          _ = (Pi.single j 1 : Fin p → ℝ) j * V j b :=
            Fintype.sum_eq_single j fun x hx ↦ by simp [hx]
          _ = V j b := by simp
    · intro ht
      have he := hs.prefix_two_energy hH hanti htwo
      have he' : weightedFrobSq H 1 X =
          weightedFrobSq H 1 (X - reconstruction U₂ V₂ s₂) + ∑ k, s₂ k ^ 2 := by
        simpa only [U₂, V₂, s₂, reconstruction] using he
      have hsum : (∑ k, s₂ k ^ 2) = s a ^ 2 + s b ^ 2 := by
        rw [Fin.sum_univ_two]
      have hden : (X * Xᵀ * H).trace = weightedFrobSq H 1 X := by
        simp [weightedFrobSq]
      have hresnonneg := weightedFrobSq_nonneg hH PosSemidef.one
        (X - reconstruction U₂ V₂ s₂)
      refine ⟨?_, ?_, ?_⟩
      · rw [hden, ← hsum]
        congr 1
        linarith
      · rw [hden, ← hsum]
        exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ht.le
      · rw [hden, ← hsum]
        apply (div_le_one ht).mpr
        linarith
  · intro U V s hX hU hV
    subst X
    have henergy : weightedFrobSq H 1 (reconstruction U V s) = ∑ m, s m ^ 2 := by
      simpa only [reconstruction] using weightedFrobSq_reconstruction (R := 1) (S := s) hU
        (by simpa using hV)
    have hvariables : (∑ m, s m ^ 2) = ∑ j, ∑ m, V j m ^ 2 * s m ^ 2 :=
      sum_variable_energies hV s
    refine ⟨henergy, henergy.trans hvariables, fun ht ↦ ⟨?_, ?_⟩⟩
    · intro j
      exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) ht.le
    · simp only [← Finset.sum_div]
      rw [← hvariables, ← henergy, div_self ht.ne']

end WantedExt.Biology.GeneralizedMatrixDecompositionWanted
