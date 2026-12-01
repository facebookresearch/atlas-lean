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

The squared reconstruction criterion is an ordinary squared Frobenius norm after multiplying
on both sides by the positive square roots of the kernels. Positive components are indexed by
the rank of this transformed matrix, which can be smaller than the data rank for singular kernels.
`exists_gmd` constructs these positive components and proves both equations of Proposition 1.
`exists_gmd_of_le_rank` attains Equation 3 for any number of columns up to the ranks of both
kernels, completing the two frames and assigning zero to any remaining components. Those extra
columns need not satisfy Proposition 1.

Source: Y. Wang, T. W. Randolph, A. Shojaie and J. Ma, *The generalized matrix decomposition
biplot and its application to microbiome data*, mSystems 4 (2019), e00504-19, Equation 3,
Proposition 1 and Discussion. DOI: 10.1128/mSystems.00504-19.
-/

@[expose] public section

namespace Matrix.GeneralizedMatrixDecomposition

open EckartYoungFrobenius
open scoped MatrixOrder

variable {n p q : ℕ}
variable {H : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin p) (Fin p) ℝ}
variable {X : Matrix (Fin n) (Fin p) ℝ}
variable {U : Matrix (Fin n) (Fin q) ℝ} {V : Matrix (Fin p) (Fin q) ℝ} {S : Fin q → ℝ}

/-- Squared Frobenius reconstruction criterion with sample and variable kernels. -/
noncomputable def weightedFrobSq (H : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) : ℝ := (X * R * Xᵀ * H).trace

private theorem sqrt_transpose (B : Matrix (Fin n) (Fin n) ℝ) : (CFC.sqrt B)ᵀ = CFC.sqrt B :=
  (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.isSymm

private theorem trace_gram (Y : Matrix (Fin n) (Fin p) ℝ) : (Y * Yᵀ).trace = frobSq Y := by
  simp [trace, diag, Matrix.mul_apply, frobSq, pow_two]

/-- With identity kernels the criterion counts the squares of the entries. -/
@[simp] theorem weightedFrobSq_one_one (X : Matrix (Fin n) (Fin p) ℝ) :
    weightedFrobSq 1 1 X = frobSq X := by simp [weightedFrobSq, trace_gram]

/-- Square-root reduction of the weighted criterion; neither kernel needs to be invertible. -/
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

/-- The weighted criterion is nonnegative for positive semidefinite kernels. -/
theorem weightedFrobSq_nonneg (hH : H.PosSemidef) (hR : R.PosSemidef)
    (X : Matrix (Fin n) (Fin p) ℝ) : 0 ≤ weightedFrobSq H R X := by
  rw [weightedFrobSq_eq_frobSq_sqrt hH hR, frobSq_eq_norm_sq]
  exact sq_nonneg _

/-- Cyclic trace identity between the sample-side and variable-side products. -/
theorem trace_kernel_cycle (X : Matrix (Fin n) (Fin p) ℝ) (H : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin p) (Fin p) ℝ) : (X * R * Xᵀ * H).trace = (Xᵀ * H * X * R).trace := by
  rw [Matrix.mul_assoc (X * R), trace_mul_comm, ← Matrix.mul_assoc]

/-- Matrix of the projection that subtracts the mean of a sample column. -/
noncomputable def centeringMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - (n : ℝ)⁻¹ • of (fun _ _ ↦ 1)

/-- Pairwise squared Euclidean distances between the rows. -/
noncomputable def sqEuclideanDistMatrix (X : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  of fun i j ↦ ∑ k, (X i k - X j k) ^ 2

private theorem centering_mul (X : Matrix (Fin n) (Fin p) ℝ) (i j) :
    (centeringMatrix n * X) i j = X i j - (n : ℝ)⁻¹ * ∑ k, X k j := by
  rw [centeringMatrix, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
  simp [Matrix.mul_apply]

private theorem centering_transpose (n : ℕ) : (centeringMatrix n)ᵀ = centeringMatrix n := by
  rw [centeringMatrix, transpose_sub, transpose_one, transpose_smul]
  rfl

private theorem center_const (hn : 0 < n) (x : Fin n → ℝ) :
    centeringMatrix n * of (fun _ j ↦ x j) = 0 := by
  ext i j
  simp [centering_mul, nsmul_eq_mul, Nat.ne_of_gt hn]

/-- Double centering a squared distance matrix recovers the Gram matrix of centered rows. -/
theorem double_center_sqEuclideanDist (hn : 0 < n) (X : Matrix (Fin n) (Fin p) ℝ) :
    (-(1 / 2 : ℝ)) • (centeringMatrix n * sqEuclideanDistMatrix X * centeringMatrix n) =
      (centeringMatrix n * X) * (centeringMatrix n * X)ᵀ := by
  let J := centeringMatrix n
  let B : Matrix (Fin n) (Fin n) ℝ := of fun _ j ↦ ∑ k, X j k ^ 2
  have hB : J * B = 0 := center_const hn _
  have ht : Bᵀ * J = 0 := by
    simpa only [transpose_mul, centering_transpose, transpose_zero, J] using congrArg transpose hB
  have hd : sqEuclideanDistMatrix X = B + Bᵀ - (2 : ℝ) • (X * Xᵀ) := by
    ext i j
    change (∑ k, (X i k - X j k) ^ 2) = (∑ k, X j k ^ 2) + (∑ k, X i k ^ 2) -
      2 * (∑ k, X i k * X j k)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  change _ • (J * _ * J) = (J * X) * (J * X)ᵀ
  rw [hd, Matrix.mul_sub, Matrix.mul_add, hB, zero_add, Matrix.sub_mul, Matrix.mul_assoc J Bᵀ,
    ht, Matrix.mul_zero, zero_sub, Matrix.mul_smul, Matrix.smul_mul, smul_neg, smul_smul,
    transpose_mul, centering_transpose]
  norm_num [Matrix.mul_assoc, J]

/-- For column-centered data the doubly centered distance kernel is the original Gram matrix. -/
theorem double_center_sqEuclideanDist_of_centered (hn : 0 < n)
    (hc : ∀ k, ∑ i, X i k = 0) :
    (-(1 / 2 : ℝ)) • (centeringMatrix n * sqEuclideanDistMatrix X * centeringMatrix n) =
      X * Xᵀ := by
  have h : centeringMatrix n * X = X := by ext i j; simp [centering_mul, hc]
  rw [double_center_sqEuclideanDist hn, h]

/-- The left and right columns are orthonormal for their kernels and the values are nonnegative. -/
def IsGMDFeasible (H : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (U : Matrix (Fin n) (Fin q) ℝ) (S : Fin q → ℝ) (V : Matrix (Fin p) (Fin q) ℝ) : Prop :=
  Uᵀ * H * U = 1 ∧ Vᵀ * R * V = 1 ∧ ∀ k, 0 ≤ S k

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

/-- Expansion of the squared residual in the kernel-orthonormal factors of Equation 3. -/
theorem weightedFrobSq_sub_expansion (hH : H.IsHermitian) (hR : R.IsHermitian)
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

/-- Proposition 1(a) follows from the two duality equations, without an invertibility hypothesis. -/
theorem eigen_equation_of_duality (hL : X * R * V = U * diagonal S)
    (hR : V * diagonal S = Xᵀ * H * U) : X * R * Xᵀ * H * U = U * diagonal S ^ 2 := by
  calc
    _ = (X * R) * (Xᵀ * H * U) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [← hR, ← Matrix.mul_assoc, hL, Matrix.mul_assoc, pow_two]

/-- Two-sided square-root transform of the data. -/
noncomputable def whiten (H : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) := CFC.sqrt H * X * CFC.sqrt R

/-- The leading singular values of a transformed matrix, in decreasing order. -/
noncomputable def componentValues (A : Matrix (Fin n) (Fin p) ℝ) (q : ℕ) (k : Fin q) : ℝ :=
  (toEuclideanLin A).singularValues k

private theorem component_pos {A : Matrix (Fin n) (Fin p) ℝ} (hq : q ≤ A.rank) (i : Fin q) :
    0 < componentValues A q i := by
  apply (toEuclideanLin A).singularValues_pos_iff_lt_finrank_range.mpr
  have hr : A.rank = Module.finrank ℝ (toEuclideanLin A).range :=
    A.rank_eq_finrank_range_toLin (EuclideanSpace.basisFun _ ℝ).toBasis
      (EuclideanSpace.basisFun _ ℝ).toBasis
  exact i.isLt.trans_le (hq.trans hr.le)

/-- Leading right singular vectors, chosen in the same basis as `truncSVD`. -/
noncomputable def rightBlock (A : Matrix (Fin n) (Fin p) ℝ) (hq : q ≤ A.rank) :
    Matrix (Fin p) (Fin q) ℝ :=
  of fun j k ↦ rightSingularBasis A (k.castLE (hq.trans (by simpa using A.rank_le_card_width))) j

/-- The corresponding left singular vectors, obtained by normalizing the images. -/
noncomputable def leftBlock (A : Matrix (Fin n) (Fin p) ℝ) (hq : q ≤ A.rank) :=
  A * rightBlock A hq * diagonal (fun k ↦ (componentValues A q k)⁻¹)

private theorem right_gram (A : Matrix (Fin n) (Fin p) ℝ) (hq : q ≤ A.rank) :
    (rightBlock A hq)ᵀ * rightBlock A hq = 1 := by
  let hqp : q ≤ p := hq.trans (by simpa using A.rank_le_card_width)
  ext i j
  have h := (rightSingularBasis A).inner_eq_ite (j.castLE hqp) (i.castLE hqp)
  simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mul_apply, rightBlock,
    Matrix.one_apply, eq_comm] using h

private theorem normal_block (A : Matrix (Fin n) (Fin p) ℝ) (hq : q ≤ A.rank) :
    Aᵀ * A * rightBlock A hq = rightBlock A hq * diagonal (fun k ↦ componentValues A q k ^ 2) := by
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
  simpa [T, toLpLin_apply, componentValues, rightBlock, j, mul_comm] using hc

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
    let D := diagonal (componentValues A q)
    A * Q = P * D ∧ Aᵀ * P = Q * D ∧ Pᵀ * P = 1 := by
  let s := componentValues A q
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

/-- Left GMD columns: apply `X R^(1/2)` to each right singular vector and divide by its value.
No inverse of a kernel is taken. -/
noncomputable def canonicalLeft (H : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (hq : q ≤ (whiten H R X).rank) :=
  X * CFC.sqrt R * rightBlock (whiten H R X) hq *
    diagonal (fun k ↦ (componentValues (whiten H R X) q k)⁻¹)

/-- Right GMD columns: apply `Xᵀ H^(1/2)` to each left singular vector and divide by its value. -/
noncomputable def canonicalRight (H : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (hq : q ≤ (whiten H R X).rank) :=
  Xᵀ * CFC.sqrt H * leftBlock (whiten H R X) hq *
    diagonal (fun k ↦ (componentValues (whiten H R X) q k)⁻¹)

/-- Column form of the two canonical lifts: divide the indicated matrix-vector products by
the corresponding positive singular value. This formula does not project away kernel parts. -/
theorem canonical_columns (hq : q ≤ (whiten H R X).rank) (k : Fin q) :
    let A := whiten H R X
    let c := (componentValues A q k)⁻¹
    (canonicalLeft H R X hq).col k = c • ((X * CFC.sqrt R) *ᵥ (rightBlock A hq).col k) ∧
    (canonicalRight H R X hq).col k = c • ((Xᵀ * CFC.sqrt H) *ᵥ (leftBlock A hq).col k) := by
  constructor <;> funext i <;>
    simp only [canonicalLeft, canonicalRight, col_apply, mul_diagonal, Pi.smul_apply,
      smul_eq_mul, mul_comm (componentValues _ _ k)⁻¹] <;> rfl

private theorem lift_blocks (hq : q ≤ (whiten H R X).rank) :
    let A := whiten H R X
    let U := canonicalLeft H R X hq
    let V := canonicalRight H R X hq
    let D := diagonal (componentValues A q)
    CFC.sqrt H * U = leftBlock A hq ∧ CFC.sqrt R * V = rightBlock A hq ∧
      U * D = X * CFC.sqrt R * rightBlock A hq ∧ V * D = Xᵀ * CFC.sqrt H * leftBlock A hq := by
  let A := whiten H R X
  let E := diagonal fun k ↦ (componentValues A q k)⁻¹
  let D := diagonal (componentValues A q)
  have hn (k : Fin q) : componentValues A q k ≠ 0 := (component_pos hq k).ne'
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

/-- With positive definite kernels, whitening preserves rank. For singular kernels use the
rank of `whiten H R X` itself to count the positive components. -/
theorem rank_whiten_of_posDef (hH : H.PosDef) (hR : R.PosDef) (X : Matrix (Fin n) (Fin p) ℝ) :
    (whiten H R X).rank = X.rank := by
  have h {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ} (hb : B.PosDef) : IsUnit (CFC.sqrt B).det := by
    apply isUnit_iff_ne_zero.mpr
    intro hz
    have he := congrArg Matrix.det (CFC.sqrt_mul_sqrt_self B hb.posSemidef.nonneg)
    rw [det_mul, hz, zero_mul] at he
    exact hb.det_pos.ne he
  rw [whiten, rank_mul_eq_left_of_isUnit_det _ _ (h hR), rank_mul_eq_right_of_isUnit_det _ _ (h hH)]

/-- The explicit GMD factors are feasible and their values are positive and nonincreasing. -/
theorem canonical_feasible (hH : H.PosSemidef) (hR : R.PosSemidef)
    (hq : q ≤ (whiten H R X).rank) :
    let S := componentValues (whiten H R X) q
    IsGMDFeasible H R (canonicalLeft H R X hq) S (canonicalRight H R X hq) ∧
      (∀ k, 0 < S k) ∧ Antitone S := by
  obtain ⟨hu, hv, _, _⟩ := lift_blocks hq
  refine ⟨⟨?_, ?_, fun k ↦ (component_pos hq k).le⟩, component_pos hq, ?_⟩
  · rw [weighted_gram hH, hu]; exact (block_facts _ hq).2.2
  · rw [weighted_gram hR, hv]; exact right_gram _ hq
  · exact fun _ _ hij ↦ (toEuclideanLin (whiten H R X)).singularValues_antitone hij

/-- Proposition 1 and its dual for the canonical lift. With a singular sample kernel, changing
left columns by vectors in its kernel is invisible to feasibility and the objective, but need
not preserve the eigenvector equation. Thus this is not a claim about every minimizer. -/
theorem canonical_duality (hH : H.PosSemidef) (hR : R.PosSemidef) (hq : q ≤ (whiten H R X).rank) :
    let U := canonicalLeft H R X hq
    let V := canonicalRight H R X hq
    let D := diagonal (componentValues (whiten H R X) q)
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
    whiten H R (canonicalLeft H R X hq * diagonal (componentValues (whiten H R X) q) *
      (canonicalRight H R X hq)ᵀ) = truncSVD (whiten H R X) q := by
  obtain ⟨hu, hv, _, _⟩ := lift_blocks hq
  let A := whiten H R X
  let D := diagonal (componentValues A q)
  let U := canonicalLeft H R X hq
  let V := canonicalRight H R X hq
  calc
    _ = (CFC.sqrt H * U) * D * (CFC.sqrt R * V)ᵀ := by
      simp only [whiten, transpose_mul, sqrt_transpose, Matrix.mul_assoc, U, V, D, A]
    _ = A * rightBlock A hq * (rightBlock A hq)ᵀ := by rw [hu, hv, ← (block_facts A hq).1]
    _ = _ := block_projection A hq

/-- Global attainment of Equation 3: the squared residual is the singular tail, and no matrix
of rank at most `q` has a smaller residual, even if either kernel is singular. -/
theorem canonical_optimal (hH : H.PosSemidef) (hR : R.PosSemidef) (hq : q ≤ (whiten H R X).rank) :
    let A := whiten H R X
    let Y := canonicalLeft H R X hq * diagonal (componentValues A q) * (canonicalRight H R X hq)ᵀ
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

/-- A reconstruction with `q` components has rank at most `q`, irrespective of feasibility. -/
theorem reconstruction_rank_le (U : Matrix (Fin n) (Fin q) ℝ) (S : Fin q → ℝ)
    (V : Matrix (Fin p) (Fin q) ℝ) : (U * diagonal S * Vᵀ).rank ≤ q :=
  (rank_mul_le_left _ _).trans (by simpa using (U * diagonal S).rank_le_card_width)

/-- At identity kernels the canonical factors give the ordinary truncated SVD, with its ordered
positive singular values and its exact Frobenius error, including when singular values coincide. -/
theorem identity_gmd (X : Matrix (Fin n) (Fin p) ℝ) (hq : q ≤ X.rank) :
    ∃ (U : Matrix (Fin n) (Fin q) ℝ) (S : Fin q → ℝ) (V : Matrix (Fin p) (Fin q) ℝ),
      Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ S = componentValues X q ∧ (∀ k, 0 < S k) ∧ Antitone S ∧
      U * diagonal S * Vᵀ = truncSVD X q ∧
      weightedFrobSq 1 1 (X - U * diagonal S * Vᵀ) = singularTailSq X q := by
  have hw (Y : Matrix (Fin n) (Fin p) ℝ) : whiten 1 1 Y = Y := by simp [whiten, CFC.sqrt_one]
  have hr : q ≤ (whiten 1 1 X).rank := (hw X).symm ▸ hq
  obtain ⟨hf, hs, ha⟩ := canonical_feasible PosSemidef.one PosSemidef.one hr
  refine ⟨_, componentValues (whiten 1 1 X) q, _, by simpa using hf.1, by simpa using hf.2.1,
    congrArg (componentValues · q) (hw X), hs, ha, ?_, ?_⟩
  · exact (hw _).symm.trans ((whiten_canonical hr).trans (congrArg (truncSVD · q) (hw X)))
  · exact (canonical_optimal PosSemidef.one PosSemidef.one hr).1.trans
      (congrArg (singularTailSq · q) (hw X))

/-- The sample and variable products have the same nonzero spectrum. Their zero multiplicities
may differ because the two spaces need not have the same dimension. -/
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

/-- Sample projection, also applicable to a new sample, in the identity variable metric. -/
noncomputable def biplotSampleCoords (V : Matrix (Fin p) (Fin q) ℝ) (x : Fin p → ℝ) := Vᵀ *ᵥ x

/-- Each sample coordinate is its dot product with the corresponding loading column. -/
theorem biplotSampleCoords_apply (V : Matrix (Fin p) (Fin q) ℝ) (x : Fin p → ℝ) (k : Fin q) :
    biplotSampleCoords V x k = x ⬝ᵥ V.col k := dotProduct_comm (V.col k) x

/-- Variable arrow, obtained by projecting a unit vector in the original variable space. -/
noncomputable def biplotVarCoords (V : Matrix (Fin p) (Fin q) ℝ) (j : Fin p) :=
  biplotSampleCoords V (Pi.single j 1)

/-- The coordinates of a variable arrow are exactly its row of loadings. -/
@[simp] theorem biplotVarCoords_apply (V : Matrix (Fin p) (Fin q) ℝ) (j : Fin p) (k : Fin q) :
    biplotVarCoords V j k = V j k := by simp [biplotVarCoords, biplotSampleCoords, mulVec_single]

/-- Duality makes the explained sum of squares exactly the decrease in residual energy. -/
theorem residual_eq_sub_component_energy (hH : H.IsHermitian) (hR : R.IsHermitian)
    (hf : IsGMDFeasible H R U S V) (hd : X * R * V = U * diagonal S) :
    weightedFrobSq H R (X - U * diagonal S * Vᵀ) = weightedFrobSq H R X - ∑ k, S k ^ 2 := by
  have hdiag : Uᵀ * H * X * R * V = diagonal S := calc
    _ = (Uᵀ * H) * (X * R * V) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hd, ← Matrix.mul_assoc, hf.1, Matrix.one_mul]
  rw [weightedFrobSq_sub_expansion hH hR hf.1 hf.2.1, hdiag]
  simp only [diagonal_apply_eq, ← sq]
  ring

/-- Fraction of total weighted variability explained by the first `k` components. Take `k = 2`
for the two-axis display. A proportion is interpreted only at strictly positive total energy. -/
noncomputable def explainedFraction (S : Fin q → ℝ) {k : ℕ} (hk : k ≤ q) (total : ℝ) : ℝ :=
  (∑ i : Fin k, S (i.castLE hk) ^ 2) / total

/-- Every prefix of a variance decomposition accounts for a fraction in the closed unit interval. -/
theorem explainedFraction_mem_Icc {k : ℕ} (hk : k ≤ q) (hH : H.PosSemidef)
    (ht : 0 < weightedFrobSq H 1 X)
    (hr : weightedFrobSq H 1 (X - U * diagonal S * Vᵀ) = weightedFrobSq H 1 X - ∑ i, S i ^ 2) :
    explainedFraction S hk (weightedFrobSq H 1 X) ∈ Set.Icc 0 1 := by
  have hsum := weightedFrobSq_nonneg hH PosSemidef.one (X - U * diagonal S * Vᵀ)
  rw [hr, sub_nonneg] at hsum
  refine ⟨div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ht.le, (div_le_one ht).mpr ?_⟩
  apply le_trans _ hsum
  rw [← Finset.sum_image (f := fun i ↦ S i ^ 2) (Fin.castLE_injective hk).injOn]
  exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg (S i)

/-- Keeping every positive component gives zero weighted residual, not necessarily zero residual
as a matrix when a kernel is singular. -/
theorem canonical_full_residual (hH : H.PosSemidef) (hR : R.PosSemidef)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    let A := whiten H R X
    weightedFrobSq H R (X - canonicalLeft H R X (le_refl A.rank) *
      diagonal (componentValues A A.rank) * (canonicalRight H R X (le_refl A.rank))ᵀ) = 0 := by
  let A := whiten H R X
  dsimp only
  rw [(canonical_optimal hH hR (le_refl A.rank)).1, singularTailSq_eq_sum_Ico]
  apply Finset.sum_eq_zero
  intro i hi
  have hr : A.rank = Module.finrank ℝ (toEuclideanLin A).range :=
    A.rank_eq_finrank_range_toLin (EuclideanSpace.basisFun _ ℝ).toBasis
      (EuclideanSpace.basisFun _ ℝ).toBasis
  have hz := (toEuclideanLin A).singularValues_eq_zero_iff_le_finrank_range.mpr
    (hr.ge.trans (Finset.mem_Ico.mp hi).1)
  simp [A] at hz
  simp [hz]

open scoped Matrix.Norms.Frobenius in
/-- At zero weighted residual the covariance-form biplot accounts for all the energy. This does
not assume duality or exact unweighted reconstruction. -/
theorem full_energy_eq_sum (hH : H.PosSemidef) (hf : IsGMDFeasible H 1 U S V)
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

/-- The squared loadings distribute the component energies among the variables. -/
theorem sum_variable_energies (hV : Vᵀ * V = 1) (S : Fin q → ℝ) :
    (∑ k, S k ^ 2) = ∑ j, ∑ k, V j k ^ 2 * S k ^ 2 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk := congrArg (fun B : Matrix (Fin q) (Fin q) ℝ ↦ B k k) hV
  have he : ∑ j, V j k ^ 2 = 1 := by simpa [Matrix.mul_apply, pow_two] using hk
  rw [← Finset.sum_mul, he, one_mul]

/-- Fraction of total variability attributed to a single variable in the covariance form. -/
noncomputable def variableShare (V : Matrix (Fin p) (Fin q) ℝ) (S : Fin q → ℝ) (total : ℝ)
    (j : Fin p) : ℝ := (∑ k, V j k ^ 2 * S k ^ 2) / total

/-- For positive total variability and zero weighted residual, the variable shares are
nonnegative and sum to one. -/
theorem variableShares_partition (hH : H.PosSemidef) (hf : IsGMDFeasible H 1 U S V)
    (hr : weightedFrobSq H 1 (X - U * diagonal S * Vᵀ) = 0) (ht : 0 < weightedFrobSq H 1 X) :
    (∀ j, 0 ≤ variableShare V S (weightedFrobSq H 1 X) j) ∧
      ∑ j, variableShare V S (weightedFrobSq H 1 X) j = 1 := by
  refine ⟨fun j ↦ div_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
    ht.le, ?_⟩
  simp only [variableShare, ← Finset.sum_div]
  rw [← sum_variable_energies (by simpa using hf.2.1), ← full_energy_eq_sum hH hf hr,
    div_self ht.ne']

/-- **Positive-component GMD (Equation 3 and Proposition 1).** Up to the effective rank, the
same ordered, positive factors attain the global rank bound and satisfy both duality equations
and the left eigenvector equation, even for semidefinite kernels. For extra zero components use
`exists_gmd_of_le_rank`, which asserts attainment without those vector equations. -/
theorem exists_gmd (hH : H.PosSemidef) (hR : R.PosSemidef) (hq : q ≤ (whiten H R X).rank) :
    ∃ (U : Matrix (Fin n) (Fin q) ℝ) (S : Fin q → ℝ) (V : Matrix (Fin p) (Fin q) ℝ),
      IsGMDFeasible H R U S V ∧ (∀ k, 0 < S k) ∧ Antitone S ∧
      X * R * V = U * diagonal S ∧ V * diagonal S = Xᵀ * H * U ∧
      X * R * Xᵀ * H * U = U * diagonal S ^ 2 ∧
      weightedFrobSq H R (X - U * diagonal S * Vᵀ) = singularTailSq (whiten H R X) q ∧
      ∀ M : Matrix (Fin n) (Fin p) ℝ, M.rank ≤ q →
        weightedFrobSq H R (X - U * diagonal S * Vᵀ) ≤ weightedFrobSq H R (X - M) := by
  obtain ⟨hf, hs, ha⟩ := canonical_feasible hH hR hq
  obtain ⟨hl, hr, he⟩ := canonical_duality hH hR hq
  exact ⟨_, _, _, hf, hs, ha, hl, hr, he, canonical_optimal hH hR hq⟩

/-- At identity variable metric, the first `k` canonical components explain a fraction between
zero and one. This includes a two-axis biplot when `2 ≤ q`. -/
theorem canonical_explainedFraction {k : ℕ} (hH : H.PosSemidef) (hq : q ≤ (whiten H 1 X).rank)
    (hk : k ≤ q) (ht : 0 < weightedFrobSq H 1 X) :
    explainedFraction (componentValues (whiten H 1 X) q) hk (weightedFrobSq H 1 X) ∈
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

/-- **Attainment of Equation 3, including zero components.** If both kernels have rank at least
`q`, their weighted orthonormal frames can be completed to `q` columns. The first
`min q (whiten H R X).rank` columns are the positive canonical factors; all additional columns
have value zero and do not change their reconstruction. The ordered singular values and global
rank bound therefore persist. Unlike `exists_gmd`, this theorem makes no assertion of the
unweighted vector equations of Proposition 1 for the freely completed zero components. -/
theorem exists_gmd_of_le_rank (hH : H.PosSemidef) (hR : R.PosSemidef) (hqH : q ≤ H.rank)
    (hqR : q ≤ R.rank) (X : Matrix (Fin n) (Fin p) ℝ) :
    ∃ (U : Matrix (Fin n) (Fin q) ℝ) (S : Fin q → ℝ) (V : Matrix (Fin p) (Fin q) ℝ),
      IsGMDFeasible H R U S V ∧ Antitone S ∧ S = componentValues (whiten H R X) q ∧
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
  have he : weightedFrobSq H R (X - U * diagonal (componentValues A q) * Vᵀ) =
      singularTailSq A q := by
    rw [show U * diagonal (componentValues A q) * Vᵀ = _ from hpad]
    exact (canonical_optimal hH hR hr).1.trans (tail_min_rank A q)
  refine ⟨U, componentValues A q, V, ⟨hU, hV, fun k ↦ T.singularValues_nonneg k⟩,
    fun _ _ hij ↦ T.singularValues_antitone hij, rfl, he, fun M hm ↦ ?_⟩
  rw [he, weightedFrobSq_eq_frobSq_sqrt hH hR, Matrix.mul_sub, Matrix.sub_mul]
  exact singularTailSq_le_frobSq_sub _ _ ((rank_mul_le_left _ _).trans ((rank_mul_le_right _
    M).trans hm))

end Matrix.GeneralizedMatrixDecomposition
