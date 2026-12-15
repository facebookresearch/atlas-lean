/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Matrix.Order
public import MathlibExt.Analysis.InnerProductSpace.EckartYoungFrobenius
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

private theorem weightedFrobSq_nonneg (hH : H.PosSemidef) (hR : R.PosSemidef)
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

private theorem residual_of_cross_diagonal (hH : H.IsHermitian) (hR : R.IsHermitian)
    (hf : IsGMDFeasible H R U S V) (hd : Uᵀ * H * X * R * V = diagonal S) :
    weightedFrobSq H R (X - U * diagonal S * Vᵀ) = weightedFrobSq H R X - ∑ k, S k ^ 2 := by
  rw [weightedFrobSq_sub_expansion hH hR hf.1 hf.2.1, hd]
  simp only [diagonal_apply_eq, ← sq]
  ring

/-- Let `H,R` be symmetric, `Uᵀ H U = Vᵀ R V = Iq`, `Sᵢ ≥ 0` for all `i`, and
`X R V = U D` with `D = diag(S)`. For `w(Y) = tr(Y R Yᵀ H)`, the energy identity is
`w(X − U D Vᵀ) = w(X) − ∑ᵢ Sᵢ²`. -/
theorem residual_eq_sub_component_energy (hH : H.IsHermitian) (hR : R.IsHermitian)
    (hf : IsGMDFeasible H R U S V) (hd : X * R * V = U * diagonal S) :
    weightedFrobSq H R (X - U * diagonal S * Vᵀ) = weightedFrobSq H R X - ∑ k, S k ^ 2 := by
  refine residual_of_cross_diagonal hH hR hf ?_
  calc
    _ = (Uᵀ * H) * (X * R * V) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hd, ← Matrix.mul_assoc, hf.1, Matrix.one_mul]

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

private theorem sum_variable_energies (hV : Vᵀ * V = 1) (S : Fin q → ℝ) :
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

-- With `R = I`, weighted duality makes the columns of `V` eigenvectors of `Aᵀ A`, `A = √H X`,
-- and keeps the cross term `Uᵀ H X V` diagonal even when `H` is singular.
private theorem normal_equations (hs : IsGMDSolution H 1 X U S V) (hH : H.PosSemidef) :
    (whiten H 1 X)ᵀ * whiten H 1 X * V = V * diagonal (fun k ↦ S k ^ 2) ∧
      Uᵀ * H * X * (1 : Matrix (Fin p) (Fin p) ℝ) * V = diagonal S := by
  obtain ⟨hl, hr⟩ := hs.weighted_duality hH PosSemidef.one
  simp only [Matrix.mul_one, Matrix.one_mul] at hl hr
  have hg : (whiten H 1 X)ᵀ * whiten H 1 X = Xᵀ * H * X := by
    rw [whiten, CFC.sqrt_one, Matrix.mul_one, transpose_mul, sqrt_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (CFC.sqrt H), CFC.sqrt_mul_sqrt_self H hH.nonneg, Matrix.mul_assoc]
  constructor
  · calc
      _ = Xᵀ * (H * (X * V)) := by rw [hg]; simp only [Matrix.mul_assoc]
      _ = Xᵀ * H * U * diagonal S := by rw [hl]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [← hr, Matrix.mul_assoc, diagonal_mul_diagonal]; simp only [sq]
  · calc
      _ = Uᵀ * (H * (X * V)) := by simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by rw [hl, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hs.1.1, Matrix.one_mul]

-- If orthonormal columns of `V` are eigenvectors of `Aᵀ A` with nonincreasing values `Sₖ²`, then
-- `Sᵢ² ≤ σᵢ(A)²`: otherwise the first `i + 1` columns would lie in the span of the first `i`
-- right singular vectors.
private theorem sq_le_sq_singularSeq {A : Matrix (Fin n) (Fin p) ℝ} (hV : Vᵀ * V = 1)
    (hS : Antitone S) (hS0 : ∀ k, 0 ≤ S k) (he : Aᵀ * A * V = V * diagonal (fun k ↦ S k ^ 2))
    (i : Fin q) : S i ^ 2 ≤ singularSeq A i ^ 2 := by
  let T := toEuclideanLin A
  let b := rightSingularBasis A
  let v (k : Fin q) : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (V.col k)
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro k l
    simpa [v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mul_apply,
      Matrix.one_apply, mul_comm] using congrFun (congrFun hV k) l
  have hb (j : Fin p) : (T.adjoint ∘ₗ T) (b j) = (T.singularValues j ^ 2) • b j := by
    have h := T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis finrank_euclideanSpace_fin j
    rw [← T.sq_singularValues_fin finrank_euclideanSpace_fin j] at h
    exact h
  have hvec (k : Fin q) : (T.adjoint ∘ₗ T) (v k) = (S k ^ 2) • v k := by
    rw [LinearMap.comp_apply, ← toEuclideanLin_conjTranspose_eq_adjoint,
      conjTranspose_eq_transpose_of_trivial]
    ext a
    have h : ((Aᵀ * A) *ᵥ V.col k) a = V a k * S k ^ 2 :=
      (congrFun (congrFun he a) k).trans (mul_diagonal _ _ _ _)
    simpa [T, v, toLpLin_apply, mulVec_mulVec, mul_comm] using h
  have hzero (j : Fin p) (k : Fin q) (hjk : T.singularValues j ^ 2 ≠ S k ^ 2) :
      inner ℝ (b j) (v k) = 0 := by
    have h := T.isSymmetric_adjoint_comp_self (b j) (v k)
    rw [hb, hvec, real_inner_smul_left, real_inner_smul_right] at h
    by_contra hx
    exact hjk (mul_right_cancel₀ hx h)
  by_contra! hlt
  let w (m : Fin (i + 1)) := v (m.castLE i.isLt)
  let u (j : {j : Fin p // j.val < i.val}) := b j
  have hsupp (j : Fin p) (hj : i.val ≤ j.val) (m : Fin (i + 1)) : inner ℝ (b j) (w m) = 0 := by
    apply hzero
    apply ne_of_lt
    calc
      T.singularValues j ^ 2 ≤ T.singularValues i ^ 2 :=
        pow_le_pow_left₀ (T.singularValues_nonneg _) (T.singularValues_antitone hj) 2
      _ < S i ^ 2 := hlt
      _ ≤ S (m.castLE i.isLt) ^ 2 :=
        pow_le_pow_left₀ (hS0 i) (hS (Fin.le_iff_val_le_val.mpr (Nat.lt_succ_iff.mp m.isLt))) 2
  have hmem (m : Fin (i + 1)) : w m ∈ Submodule.span ℝ (Set.range u) := by
    rw [← b.sum_repr' (w m)]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    by_cases hj : j.val < i.val
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
    · rw [hsupp j (not_lt.mp hj) m, zero_smul]
      exact Submodule.zero_mem _
  have hcard : Fintype.card {j : Fin p // j.val < i.val} ≤ i.val :=
    (Fintype.card_le_of_injective (fun j ↦ (⟨j.1.val, j.2⟩ : Fin i.val))
      fun _ _ h ↦ by ext; simpa using congrArg Fin.val h).trans_eq (Fintype.card_fin _)
  have hli : LinearIndependent ℝ w := (hv.comp _ (Fin.castLE_injective _)).linearIndependent
  have h := (Submodule.finrank_mono (Submodule.span_le.mpr (Set.range_subset_iff.mpr hmem))).trans
    ((finrank_range_le_card (R := ℝ) u).trans hcard)
  rw [finrank_span_eq_card hli, Fintype.card_fin] at h
  omega

private theorem frobSq_eq_head_add_tail (A : Matrix (Fin n) (Fin p) ℝ) {k : ℕ} (hk : k ≤ p) :
    frobSq A = ∑ i : Fin k, singularSeq A i ^ 2 + singularTailSq A k := by
  have h0 : frobSq A = singularTailSq A 0 := by
    rw [frobSq_eq_sum_sq_singularSeq, singularTailSq]
    exact Finsupp.sum_congr fun j _ ↦ (ite_eq_left (Nat.zero_le j)).symm
  rw [h0, singularTailSq_eq_sum_Ico, singularTailSq_eq_sum_Ico, Nat.Ico_zero_eq_range,
    ← Finset.sum_range_add_sum_Ico _ hk, Fin.sum_univ_eq_sum_range (fun i ↦ singularSeq A i ^ 2)]
  rfl

/-- **Optimality of ordered GMD prefixes.** Let `H` be positive semidefinite and `R = I`, and
let `(U,S,V)` minimize `w(X − U diag(S) Vᵀ)`, `w(E) = tr(E Eᵀ H)`, under
`Uᵀ H U = Vᵀ V = Iq` and `Sᵢ ≥ 0`, with `S` nonincreasing. For `k ≤ q`, the first `k` columns
of `U` and `V` with the first `k` values of `S` minimize the same problem with `k` components,
and their residual is `w(X) − ∑_{i<k} Sᵢ²`.

Source: G. I. Allen, L. Grosenick and J. Taylor, *A generalized least-square matrix decomposition*
(Section 2.3, Theorem 1 and Corollary 4), https://doi.org/10.1080/01621459.2013.852978,
construct the GMD solution from the singular value decomposition of the whitened matrix and show
that its values are unique up to multiplicity. That the ordered prefixes of every minimizer are
minimizers, for positive semidefinite `H` and repeated values included, and their residual formula
are derived here. -/
theorem IsGMDSolution.prefix (hs : IsGMDSolution H 1 X U S V) (hH : H.PosSemidef)
    (hS : Antitone S) {k : ℕ} (hk : k ≤ q) :
    IsGMDSolution H 1 X (U.submatrix id (Fin.castLE hk)) (fun i ↦ S (i.castLE hk))
        (V.submatrix id (Fin.castLE hk)) ∧
      weightedFrobSq H 1 (X - U.submatrix id (Fin.castLE hk) *
          diagonal (fun i ↦ S (i.castLE hk)) * (V.submatrix id (Fin.castLE hk))ᵀ) =
        weightedFrobSq H 1 X - ∑ i : Fin k, S (i.castLE hk) ^ 2 := by
  set c := Fin.castLE hk
  have hc : Function.Injective c := Fin.castLE_injective hk
  obtain ⟨hnormal, hcross⟩ := normal_equations hs hH
  have hf : IsGMDFeasible H 1 (U.submatrix id c) (fun i ↦ S (c i)) (V.submatrix id c) := by
    refine ⟨?_, ?_, fun i ↦ hs.1.2.2 _⟩
    · change (Uᵀ * H * U).submatrix c c = 1
      rw [hs.1.1, submatrix_one c hc]
    · change (Vᵀ * (1 : Matrix (Fin p) (Fin p) ℝ) * V).submatrix c c = 1
      rw [hs.1.2.1, submatrix_one c hc]
  have hd : (U.submatrix id c)ᵀ * H * X * (1 : Matrix (Fin p) (Fin p) ℝ) * V.submatrix id c =
      diagonal (fun i ↦ S (c i)) := by
    change (Uᵀ * H * X * (1 : Matrix (Fin p) (Fin p) ℝ) * V).submatrix c c = _
    rw [hcross, submatrix_diagonal S c hc]
    rfl
  have hres := residual_of_cross_diagonal hH.isHermitian isHermitian_one hf hd
  refine ⟨solution_of_rank_optimal hf fun M hM ↦ ?_, hres⟩
  obtain ⟨U₁, S₁, V₁, sol, -, -, htail, -⟩ := exists_gmd_of_le_rank hH PosSemidef.one
    (frame_rank_le hs.1.1) (frame_rank_le hs.1.2.1) X
  have hfull := (hs.2 U₁ S₁ V₁ sol.1).trans_eq htail
  rw [residual_of_cross_diagonal hH.isHermitian isHermitian_one hs.1 hcross] at hfull
  have hqp : q ≤ p := by simpa [rank_one] using frame_rank_le hs.1.2.1
  have hle := sq_le_sq_singularSeq (by simpa using hs.1.2.1) hS hs.1.2.2 hnormal
  set A := whiten H 1 X
  have hw : weightedFrobSq H 1 X = frobSq A := weightedFrobSq_eq_frobSq_sqrt hH PosSemidef.one X
  rw [hw, frobSq_eq_head_add_tail A hqp] at hfull
  have hgap (i : Fin q) : 0 ≤ singularSeq A i ^ 2 - S i ^ 2 := sub_nonneg.mpr (hle i)
  have hsum : ∑ i : Fin q, (singularSeq A i ^ 2 - S i ^ 2) = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg fun i _ ↦ hgap i)
    rw [Finset.sum_sub_distrib]
    linarith
  have heq (i : Fin q) : S i ^ 2 = singularSeq A i ^ 2 := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hgap i).mp hsum i (Finset.mem_univ _)
    linarith
  have hhead : ∑ i : Fin k, S (c i) ^ 2 = ∑ i : Fin k, singularSeq A i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ heq (c i)
  rw [hres, hw, frobSq_eq_head_add_tail A (hk.trans hqp), hhead, add_sub_cancel_left,
    weightedFrobSq_eq_frobSq_sqrt hH PosSemidef.one, Matrix.mul_sub, Matrix.sub_mul]
  exact singularTailSq_le_frobSq_sub _ _ ((rank_mul_le_left _ _).trans ((rank_mul_le_right _
    M).trans hM))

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
