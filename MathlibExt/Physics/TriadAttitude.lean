/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.EuclideanCross
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import MathlibExt.LinearAlgebra.CrossProduct


/-!
# TRIAD attitude from two vector observations

Given unit reference vectors `r₁`, `r₂` and unit body vectors `b₁`, `b₂` in `ℝ³` with
nonzero cross products, normalizing the cross products gives `r₃` and `b₃`, and the TRIAD
matrix `A_T = b₁ r₁ᵀ + b₃ r₃ᵀ + (b₁ × b₃) (r₁ × r₃)ᵀ` is the sum of outer products of the
coordinate vectors. The triples `r₁`, `r₃`, `r₁ × r₃` and `b₁`, `b₃`, `b₁ × b₃` are
right-handed orthonormal bases, so `A_T` maps one basis to the other: `A_T ∈ SO(3)` with
`A_T r₁ = b₁` and `A_T r₃ = b₃`. Decomposing `r₂` and `b₂` along these bases shows
`A_T r₂ = b₂` iff `⟪b₁, b₂⟫ = ⟪r₁, r₂⟫`, and under this equality any rotation sending
`r₁` to `b₁` and `r₂` to `b₂` agrees with `A_T` on a basis, hence equals `A_T`.

## Main results

* `MathlibExt.Physics.triad_attitude`: the three TRIAD claims above.

Source: F. L. Markley, *Attitude Determination Using Two Vector Measurements*, NASA Goddard
Space Flight Center (1998), section "TRIAD", Eqs. (3)–(9) and the paragraph after Eq. (14),
https://ntrs.nasa.gov/citations/19990052720.
-/

open scoped RealInnerProductSpace Matrix

namespace MathlibExt.Physics

local notation "V3" => EuclideanSpace ℝ (Fin 3)

/-- A unit vector has inner product one with itself. -/
private lemma inner_self_of_norm_one (x : V3) (hx : ‖x‖ = 1) : ⟪x, x⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, hx, one_pow]

/-- Scaling by the inverse norm preserves orthogonality on the right. -/
private lemma inner_smul_inv_norm_right (x w : V3) (h : ⟪x, w⟫ = 0) :
    ⟪x, ‖w‖⁻¹ • w⟫ = 0 := by
  rw [real_inner_smul_right, h, mul_zero]

/-- Lagrange's identity for an orthonormal pair: `x × z` has squared norm one. -/
private lemma inner_cross_self_of_orth (x z : V3) (hx : ‖x‖ = 1) (hz : ‖z‖ = 1)
    (hxz : ⟪x, z⟫ = 0) :
    ⟪EuclideanSpace.cross x z, EuclideanSpace.cross x z⟫ = 1 := by
  have hzx : ⟪z, x⟫ = 0 := by rw [real_inner_comm]; exact hxz
  rw [EuclideanSpace.inner_cross_cross, inner_self_of_norm_one x hx,
    inner_self_of_norm_one z hz, hxz, hzx, mul_one, mul_zero, sub_zero]

/-- For an orthonormal pair, `z × (x × z) = x`. -/
private lemma cross_orth_cross (x z : V3) (hz : ‖z‖ = 1) (hxz : ⟪x, z⟫ = 0) :
    EuclideanSpace.cross z (EuclideanSpace.cross x z) = x := by
  have h1 : EuclideanSpace.cross (EuclideanSpace.cross x z) z = -x := by
    rw [EuclideanSpace.cross_cross_eq_smul_sub_smul, hxz, inner_self_of_norm_one z hz,
      zero_smul, one_smul, zero_sub]
  have h2 := EuclideanSpace.cross_anticomm (EuclideanSpace.cross x z) z
  rw [h1] at h2
  simpa using h2.symm

/-- The squared norm of a cross product of unit vectors via Lagrange's identity. -/
private lemma norm_cross_sq (x y : V3) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖EuclideanSpace.cross x y‖ ^ 2 = 1 - ⟪x, y⟫ ^ 2 := by
  have h := EuclideanSpace.inner_cross_cross x y x y
  rw [real_inner_self_eq_norm_sq] at h
  rw [inner_self_of_norm_one x hx, inner_self_of_norm_one y hy] at h
  have hyx : ⟪y, x⟫ = ⟪x, y⟫ := by rw [real_inner_comm]
  have hsq : ⟪x, y⟫ * ⟪x, y⟫ = ⟪x, y⟫ ^ 2 := (pow_two _).symm
  rw [hyx, hsq, mul_one] at h
  exact h

/-- Cross-product norms agree when the inner products of unit vectors agree. -/
private lemma norm_cross_eq_of_inner_eq (r₁ r₂ b₁ b₂ : V3) (hr₁ : ‖r₁‖ = 1)
    (hr₂ : ‖r₂‖ = 1) (hb₁ : ‖b₁‖ = 1) (hb₂ : ‖b₂‖ = 1)
    (h : ⟪b₁, b₂⟫ = ⟪r₁, r₂⟫) :
    ‖EuclideanSpace.cross r₁ r₂‖ = ‖EuclideanSpace.cross b₁ b₂‖ := by
  have e1 := norm_cross_sq r₁ r₂ hr₁ hr₂
  have e2 := norm_cross_sq b₁ b₂ hb₁ hb₂
  rw [h] at e2
  have hsq : ‖EuclideanSpace.cross r₁ r₂‖ ^ 2 = ‖EuclideanSpace.cross b₁ b₂‖ ^ 2 := by
    rw [e1, e2]
  rw [sq_eq_sq_iff_abs_eq_abs] at hsq
  rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at hsq
  exact hsq

/-- For a unit vector `x` with `x × y ≠ 0`, `y` decomposes along `x` and `n × x`,
where `n` is the normalized cross product `‖x × y‖⁻¹ • (x × y)`:
`y = ⟪x, y⟫ • x + ‖x × y‖ • (n × x)`. -/
private lemma decomp_of_cross (x y : V3) (hx : ‖x‖ = 1)
    (hw : EuclideanSpace.cross x y ≠ 0) :
    y = ⟪x, y⟫ • x + ‖EuclideanSpace.cross x y‖ •
      EuclideanSpace.cross (‖EuclideanSpace.cross x y‖⁻¹ • EuclideanSpace.cross x y) x := by
  have hxx : ⟪x, x⟫ = 1 := inner_self_of_norm_one x hx
  have hyx : ⟪y, x⟫ = ⟪x, y⟫ := by rw [real_inner_comm]
  have hnorm : ‖EuclideanSpace.cross x y‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  have hcc : EuclideanSpace.cross (EuclideanSpace.cross x y) x = y - ⟪x, y⟫ • x := by
    rw [EuclideanSpace.cross_cross_eq_smul_sub_smul, hxx, hyx, one_smul]
  have hlin : EuclideanSpace.cross (‖EuclideanSpace.cross x y‖⁻¹ • EuclideanSpace.cross x y)
      x = ‖EuclideanSpace.cross x y‖⁻¹ • EuclideanSpace.cross (EuclideanSpace.cross x y) x := by
    rw [map_smul, LinearMap.smul_apply]
  rw [hlin, ← mul_smul, mul_inv_cancel₀ hnorm, one_smul, hcc, add_sub_cancel]

/-- The matrix with columns `x`, `z`, `x × z`, as coordinate vectors. -/
private noncomputable def triadMat (x z : V3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.transpose (Matrix.of ![WithLp.ofLp x, WithLp.ofLp z,
    WithLp.ofLp (EuclideanSpace.cross x z)])

/-- The triad matrix has determinant one (right-handed orthonormal basis). -/
private lemma triadMat_det (x z : V3) (hx : ‖x‖ = 1) (hz : ‖z‖ = 1)
    (hxz : ⟪x, z⟫ = 0) : (triadMat x z).det = 1 := by
  have hQx : EuclideanSpace.cross z (EuclideanSpace.cross x z) = x :=
    cross_orth_cross x z hz hxz
  unfold triadMat
  rw [← Matrix.det_transpose, Matrix.transpose_transpose]
  change Matrix.det ![WithLp.ofLp x, WithLp.ofLp z,
    WithLp.ofLp (EuclideanSpace.cross x z)] = 1
  rw [← triple_product_eq_det, ← EuclideanSpace.ofLp_cross,
    ← EuclideanSpace.inner_eq_ofLp_dotProduct, hQx]
  exact inner_self_of_norm_one x hx

/-- The triad matrix is a unit. -/
private lemma triadMat_isUnit (x z : V3) (hx : ‖x‖ = 1) (hz : ‖z‖ = 1)
    (hxz : ⟪x, z⟫ = 0) : IsUnit (triadMat x z) := by
  rw [Matrix.isUnit_iff_isUnit_det, triadMat_det x z hx hz hxz]
  exact isUnit_one

/-- Right cancellation by the triad matrix. -/
private lemma eq_of_mul_triadMat_eq (x z : V3) (hx : ‖x‖ = 1) (hz : ‖z‖ = 1)
    (hxz : ⟪x, z⟫ = 0) (A B : Matrix (Fin 3) (Fin 3) ℝ)
    (h : A * triadMat x z = B * triadMat x z) : A = B :=
  IsUnit.mul_right_cancel (triadMat_isUnit x z hx hz hxz) h

/-- The TRIAD matrix from two orthonormal triads, as a sum of outer products. -/
private noncomputable def triadMatrix (r₁ r₃ b₁ b₃ : V3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.vecMulVec (WithLp.ofLp b₁) (WithLp.ofLp r₁) +
  Matrix.vecMulVec (WithLp.ofLp b₃) (WithLp.ofLp r₃) +
  Matrix.vecMulVec (WithLp.ofLp (EuclideanSpace.cross b₁ b₃))
    (WithLp.ofLp (EuclideanSpace.cross r₁ r₃))

/-- The action of the TRIAD matrix on a coordinate vector. -/
private lemma triadMatrix_mulVec (r₁ r₃ b₁ b₃ p : V3) :
    triadMatrix r₁ r₃ b₁ b₃ *ᵥ WithLp.ofLp p =
      (WithLp.ofLp r₁ ⬝ᵥ WithLp.ofLp p) • WithLp.ofLp b₁ +
      (WithLp.ofLp r₃ ⬝ᵥ WithLp.ofLp p) • WithLp.ofLp b₃ +
      (WithLp.ofLp (EuclideanSpace.cross r₁ r₃) ⬝ᵥ WithLp.ofLp p) •
        WithLp.ofLp (EuclideanSpace.cross b₁ b₃) := by
  simp [triadMatrix, Matrix.add_mulVec, Matrix.vecMulVec_mulVec]

/-- Transposing the TRIAD matrix swaps the two triads. -/
private lemma triadMatrix_transpose (r₁ r₃ b₁ b₃ : V3) :
    (triadMatrix r₁ r₃ b₁ b₃)ᵀ = triadMatrix b₁ b₃ r₁ r₃ := by
  simp [triadMatrix, Matrix.transpose_add, Matrix.transpose_vecMulVec]

/-- A matrix is determined on the triad's columns by its action on them. -/
private lemma mul_triadMat_eq_of_mulVec_eq (M : Matrix (Fin 3) (Fin 3) ℝ) (x₁ z₁ x₂ z₂ : V3)
    (h₀ : M *ᵥ WithLp.ofLp x₁ = WithLp.ofLp x₂)
    (h₁ : M *ᵥ WithLp.ofLp z₁ = WithLp.ofLp z₂)
    (h₂ : M *ᵥ WithLp.ofLp (EuclideanSpace.cross x₁ z₁) =
      WithLp.ofLp (EuclideanSpace.cross x₂ z₂)) :
    M * triadMat x₁ z₁ = triadMat x₂ z₂ := by
  have e : ∀ i j, (M * triadMat x₁ z₁) i j =
      (M *ᵥ ![WithLp.ofLp x₁, WithLp.ofLp z₁, WithLp.ofLp (EuclideanSpace.cross x₁ z₁)] j) i := by
    intro i j
    simp only [Matrix.mul_apply, triadMat, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.mulVec, dotProduct]
  have c : ∀ i j, triadMat x₂ z₂ i j =
      ![WithLp.ofLp x₂, WithLp.ofLp z₂, WithLp.ofLp (EuclideanSpace.cross x₂ z₂)] j i := by
    intro i j
    simp only [triadMat, Matrix.transpose_apply, Matrix.of_apply]
  ext i j
  fin_cases j <;> simp [e, c, h₀, h₁, h₂, -EuclideanSpace.ofLp_cross]

/-- Let `r₁`, `r₂` be unit reference-frame vectors and `b₁`, `b₂` unit body-frame vectors in
`ℝ³`, with both cross products nonzero. Normalize these cross products to obtain `r₃` and `b₃`,
and set `A_T = b₁ r₁ᵀ + b₃ r₃ᵀ + (b₁ × b₃) (r₁ × r₃)ᵀ`. Then:

1. `A_T ∈ SO(3)`, `A_T r₁ = b₁`, and `A_T r₃ = b₃`;
2. `A_T r₂ = b₂` if and only if `⟪b₁, b₂⟫ = ⟪r₁, r₂⟫`;
3. under this inner-product equality, `A_T` is the unique matrix in `SO(3)` mapping `r₁` to
   `b₁` and `r₂` to `b₂`.

Matrix outer products and matrix-vector multiplication use the coordinates `WithLp.ofLp`.

Source: F. L. Markley, *Attitude Determination Using Two Vector Measurements*, NASA Goddard
Space Flight Center (1998), section "TRIAD", Eqs. (3)–(9) and the paragraph after Eq. (14),
https://ntrs.nasa.gov/citations/19990052720. -/
public theorem triad_attitude (r₁ r₂ b₁ b₂ : EuclideanSpace ℝ (Fin 3))
    (hr₁ : ‖r₁‖ = 1) (hr₂ : ‖r₂‖ = 1) (hb₁ : ‖b₁‖ = 1) (hb₂ : ‖b₂‖ = 1)
    (hr_cross : EuclideanSpace.cross r₁ r₂ ≠ 0)
    (hb_cross : EuclideanSpace.cross b₁ b₂ ≠ 0) :
    let r₃ := ‖EuclideanSpace.cross r₁ r₂‖⁻¹ • EuclideanSpace.cross r₁ r₂
    let b₃ := ‖EuclideanSpace.cross b₁ b₂‖⁻¹ • EuclideanSpace.cross b₁ b₂
    let A_T : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.vecMulVec (WithLp.ofLp b₁) (WithLp.ofLp r₁) +
      Matrix.vecMulVec (WithLp.ofLp b₃) (WithLp.ofLp r₃) +
      Matrix.vecMulVec (WithLp.ofLp (EuclideanSpace.cross b₁ b₃))
        (WithLp.ofLp (EuclideanSpace.cross r₁ r₃))
    (A_T ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      A_T *ᵥ WithLp.ofLp r₁ = WithLp.ofLp b₁ ∧
      A_T *ᵥ WithLp.ofLp r₃ = WithLp.ofLp b₃) ∧
    (A_T *ᵥ WithLp.ofLp r₂ = WithLp.ofLp b₂ ↔ ⟪b₁, b₂⟫ = ⟪r₁, r₂⟫) ∧
    (⟪b₁, b₂⟫ = ⟪r₁, r₂⟫ → ∀ A : Matrix (Fin 3) (Fin 3) ℝ,
      A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ →
      A *ᵥ WithLp.ofLp r₁ = WithLp.ofLp b₁ →
      A *ᵥ WithLp.ofLp r₂ = WithLp.ofLp b₂ → A = A_T) := by
  intro r₃ b₃ A_T
  have hr₃def : r₃ = ‖EuclideanSpace.cross r₁ r₂‖⁻¹ • EuclideanSpace.cross r₁ r₂ := rfl
  have hb₃def : b₃ = ‖EuclideanSpace.cross b₁ b₂‖⁻¹ • EuclideanSpace.cross b₁ b₂ := rfl
  have hAT : A_T = triadMatrix r₁ r₃ b₁ b₃ := rfl
  have hr₃ : ‖r₃‖ = 1 := by
    rw [hr₃def]
    exact norm_smul_inv_norm hr_cross
  have hb₃ : ‖b₃‖ = 1 := by
    rw [hb₃def]
    exact norm_smul_inv_norm hb_cross
  have hr₁₃ : ⟪r₁, r₃⟫ = 0 := by
    rw [hr₃def]
    exact inner_smul_inv_norm_right _ _ (EuclideanSpace.inner_self_cross _ _)
  have hb₁₃ : ⟪b₁, b₃⟫ = 0 := by
    rw [hb₃def]
    exact inner_smul_inv_norm_right _ _ (EuclideanSpace.inner_self_cross _ _)
  have hrr11 : ⟪r₁, r₁⟫ = 1 := inner_self_of_norm_one r₁ hr₁
  have hrr33 : ⟪r₃, r₃⟫ = 1 := inner_self_of_norm_one r₃ hr₃
  have hrrww : ⟪EuclideanSpace.cross r₁ r₃, EuclideanSpace.cross r₁ r₃⟫ = 1 :=
    inner_cross_self_of_orth r₁ r₃ hr₁ hr₃ hr₁₃
  have hrr31 : ⟪r₃, r₁⟫ = 0 := by rw [real_inner_comm]; exact hr₁₃
  have hrr1w : ⟪r₁, EuclideanSpace.cross r₁ r₃⟫ = 0 :=
    EuclideanSpace.inner_self_cross r₁ r₃
  have hrrw1 : ⟪EuclideanSpace.cross r₁ r₃, r₁⟫ = 0 := by
    rw [real_inner_comm]; exact hrr1w
  have hrr3w : ⟪r₃, EuclideanSpace.cross r₁ r₃⟫ = 0 :=
    EuclideanSpace.inner_cross_self r₁ r₃
  have hrrw3 : ⟪EuclideanSpace.cross r₁ r₃, r₃⟫ = 0 := by
    rw [real_inner_comm]; exact hrr3w
  have hbb11 : ⟪b₁, b₁⟫ = 1 := inner_self_of_norm_one b₁ hb₁
  have hbb33 : ⟪b₃, b₃⟫ = 1 := inner_self_of_norm_one b₃ hb₃
  have hbbww : ⟪EuclideanSpace.cross b₁ b₃, EuclideanSpace.cross b₁ b₃⟫ = 1 :=
    inner_cross_self_of_orth b₁ b₃ hb₁ hb₃ hb₁₃
  have hbb31 : ⟪b₃, b₁⟫ = 0 := by rw [real_inner_comm]; exact hb₁₃
  have hbb1w : ⟪b₁, EuclideanSpace.cross b₁ b₃⟫ = 0 :=
    EuclideanSpace.inner_self_cross b₁ b₃
  have hbbw1 : ⟪EuclideanSpace.cross b₁ b₃, b₁⟫ = 0 := by
    rw [real_inner_comm]; exact hbb1w
  have hbb3w : ⟪b₃, EuclideanSpace.cross b₁ b₃⟫ = 0 :=
    EuclideanSpace.inner_cross_self b₁ b₃
  have hbbw3 : ⟪EuclideanSpace.cross b₁ b₃, b₃⟫ = 0 := by
    rw [real_inner_comm]; exact hbb3w
  have hA_r₁ : A_T *ᵥ WithLp.ofLp r₁ = WithLp.ofLp b₁ := by
    simp only [hAT, triadMatrix_mulVec, ← EuclideanSpace.inner_eq_ofLp_dotProduct, hrr11,
      hrr31, hrrw1, one_smul, zero_smul, add_zero]
  have hA_r₃ : A_T *ᵥ WithLp.ofLp r₃ = WithLp.ofLp b₃ := by
    simp only [hAT, triadMatrix_mulVec, ← EuclideanSpace.inner_eq_ofLp_dotProduct, hr₁₃, hrr33,
      hrrw3, zero_smul, one_smul, zero_add, add_zero]
  have hA_wr : A_T *ᵥ WithLp.ofLp (EuclideanSpace.cross r₁ r₃) =
      WithLp.ofLp (EuclideanSpace.cross b₁ b₃) := by
    simp only [hAT, triadMatrix_mulVec, ← EuclideanSpace.inner_eq_ofLp_dotProduct, hrr1w,
      hrr3w, hrrww, zero_smul, one_smul, zero_add]
  have hATt : A_Tᵀ = triadMatrix b₁ b₃ r₁ r₃ := by rw [hAT, triadMatrix_transpose]
  have hAt_b₁ : A_Tᵀ *ᵥ WithLp.ofLp b₁ = WithLp.ofLp r₁ := by
    simp only [hATt, triadMatrix_mulVec, ← EuclideanSpace.inner_eq_ofLp_dotProduct, hbb11,
      hbb31, hbbw1, one_smul, zero_smul, add_zero]
  have hAt_b₃ : A_Tᵀ *ᵥ WithLp.ofLp b₃ = WithLp.ofLp r₃ := by
    simp only [hATt, triadMatrix_mulVec, ← EuclideanSpace.inner_eq_ofLp_dotProduct, hb₁₃,
      hbb33, hbbw3, zero_smul, one_smul, zero_add, add_zero]
  have hAt_wb : A_Tᵀ *ᵥ WithLp.ofLp (EuclideanSpace.cross b₁ b₃) =
      WithLp.ofLp (EuclideanSpace.cross r₁ r₃) := by
    simp only [hATt, triadMatrix_mulVec, ← EuclideanSpace.inner_eq_ofLp_dotProduct, hbb1w,
      hbb3w, hbbww, zero_smul, one_smul, zero_add]
  have hM_r₁ : (A_Tᵀ * A_T) *ᵥ WithLp.ofLp r₁ = WithLp.ofLp r₁ := by
    rw [← Matrix.mulVec_mulVec, hA_r₁, hAt_b₁]
  have hM_r₃ : (A_Tᵀ * A_T) *ᵥ WithLp.ofLp r₃ = WithLp.ofLp r₃ := by
    rw [← Matrix.mulVec_mulVec, hA_r₃, hAt_b₃]
  have hM_wr : (A_Tᵀ * A_T) *ᵥ WithLp.ofLp (EuclideanSpace.cross r₁ r₃) =
      WithLp.ofLp (EuclideanSpace.cross r₁ r₃) := by
    rw [← Matrix.mulVec_mulVec, hA_wr, hAt_wb]
  have hMQt : (A_Tᵀ * A_T) * triadMat r₁ r₃ = triadMat r₁ r₃ :=
    mul_triadMat_eq_of_mulVec_eq _ _ _ _ _ hM_r₁ hM_r₃ hM_wr
  have hM : A_Tᵀ * A_T = 1 := by
    apply eq_of_mul_triadMat_eq r₁ r₃ hr₁ hr₃ hr₁₃
    rw [one_mul]
    exact hMQt
  have hO : A_T ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    (Matrix.mem_orthogonalGroup_iff' _ _).mpr hM
  have hAQ : A_T * triadMat r₁ r₃ = triadMat b₁ b₃ :=
    mul_triadMat_eq_of_mulVec_eq _ _ _ _ _ hA_r₁ hA_r₃ hA_wr
  have hdet : A_T.det = 1 := by
    have h := congrArg Matrix.det hAQ
    rw [Matrix.det_mul, triadMat_det r₁ r₃ hr₁ hr₃ hr₁₃,
      triadMat_det b₁ b₃ hb₁ hb₃ hb₁₃, mul_one] at h
    exact h
  have hSO : A_T ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨hO, hdet⟩
  have hIff : A_T *ᵥ WithLp.ofLp r₂ = WithLp.ofLp b₂ ↔ ⟪b₁, b₂⟫ = ⟪r₁, r₂⟫ := by
    constructor
    · intro h
      have hpres : ∀ x y : Fin 3 → ℝ, (A_T *ᵥ x) ⬝ᵥ (A_T *ᵥ y) = x ⬝ᵥ y := by
        intro x y
        rw [dotProduct_comm (A_T *ᵥ x) (A_T *ᵥ y), ← Matrix.dotProduct_transpose_mulVec,
          Matrix.mulVec_mulVec, hM, Matrix.one_mulVec]
      have e : (A_T *ᵥ WithLp.ofLp r₁) ⬝ᵥ (A_T *ᵥ WithLp.ofLp r₂) =
          WithLp.ofLp r₁ ⬝ᵥ WithLp.ofLp r₂ := hpres _ _
      rw [hA_r₁, h] at e
      simpa [EuclideanSpace.inner_eq_ofLp_dotProduct] using e
    · intro h
      have hn : ‖EuclideanSpace.cross r₁ r₂‖ = ‖EuclideanSpace.cross b₁ b₂‖ :=
        norm_cross_eq_of_inner_eq r₁ r₂ b₁ b₂ hr₁ hr₂ hb₁ hb₂ h
      have hr31 : EuclideanSpace.cross r₃ r₁ = -EuclideanSpace.cross r₁ r₃ :=
        (EuclideanSpace.cross_anticomm _ _).symm
      have hb31 : EuclideanSpace.cross b₃ b₁ = -EuclideanSpace.cross b₁ b₃ :=
        (EuclideanSpace.cross_anticomm _ _).symm
      have hAw : A_T *ᵥ WithLp.ofLp (EuclideanSpace.cross r₃ r₁) =
          WithLp.ofLp (EuclideanSpace.cross b₃ b₁) := by
        rw [hr31, hb31, WithLp.ofLp_neg, WithLp.ofLp_neg, ← Matrix.mulVecLin_apply, map_neg,
          Matrix.mulVecLin_apply, hA_wr]
      rw [decomp_of_cross r₁ r₂ hr₁ hr_cross, decomp_of_cross b₁ b₂ hb₁ hb_cross,
        WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul, WithLp.ofLp_add,
        WithLp.ofLp_smul, WithLp.ofLp_smul, ← Matrix.mulVecLin_apply, map_add, map_smul,
        map_smul, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, hA_r₁, hAw, ← h, hn]
  have huniq : ⟪b₁, b₂⟫ = ⟪r₁, r₂⟫ → ∀ A : Matrix (Fin 3) (Fin 3) ℝ,
      A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ →
      A *ᵥ WithLp.ofLp r₁ = WithLp.ofLp b₁ →
      A *ᵥ WithLp.ofLp r₂ = WithLp.ofLp b₂ → A = A_T := by
    intro h A hSOA hAr₁ hAr₂
    have hOA : A ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
      (Matrix.mem_specialOrthogonalGroup_iff.mp hSOA).1
    have hdetA : A.det = 1 := (Matrix.mem_specialOrthogonalGroup_iff.mp hSOA).2
    have hn : ‖EuclideanSpace.cross r₁ r₂‖ = ‖EuclideanSpace.cross b₁ b₂‖ :=
      norm_cross_eq_of_inner_eq r₁ r₂ b₁ b₂ hr₁ hr₂ hb₁ hb₂ h
    have hcross : A *ᵥ WithLp.ofLp (EuclideanSpace.cross r₁ r₂) =
        WithLp.ofLp (EuclideanSpace.cross b₁ b₂) := by
      have h := Matrix.mulVec_cross_mulVec_of_mem_orthogonalGroup hOA (WithLp.ofLp r₁)
        (WithLp.ofLp r₂)
      rw [hAr₁, hAr₂, hdetA, one_smul] at h
      rw [EuclideanSpace.ofLp_cross, EuclideanSpace.ofLp_cross]
      exact h.symm
    have hAr₃ : A *ᵥ WithLp.ofLp r₃ = WithLp.ofLp b₃ := by
      rw [hr₃def, hb₃def, WithLp.ofLp_smul, WithLp.ofLp_smul, ← Matrix.mulVecLin_apply,
        map_smul, Matrix.mulVecLin_apply, hcross, hn]
    have hAw : A *ᵥ WithLp.ofLp (EuclideanSpace.cross r₁ r₃) =
        WithLp.ofLp (EuclideanSpace.cross b₁ b₃) := by
      have h := Matrix.mulVec_cross_mulVec_of_mem_orthogonalGroup hOA (WithLp.ofLp r₁)
        (WithLp.ofLp r₃)
      rw [hAr₁, hAr₃, hdetA, one_smul] at h
      rw [EuclideanSpace.ofLp_cross, EuclideanSpace.ofLp_cross]
      exact h.symm
    have hAQR : A * triadMat r₁ r₃ = triadMat b₁ b₃ :=
      mul_triadMat_eq_of_mulVec_eq _ _ _ _ _ hAr₁ hAr₃ hAw
    have hfin : A * triadMat r₁ r₃ = A_T * triadMat r₁ r₃ := by rw [hAQR, hAQ]
    exact eq_of_mul_triadMat_eq r₁ r₃ hr₁ hr₃ hr₁₃ A A_T hfin
  exact ⟨⟨hSO, hA_r₁, hA_r₃⟩, hIff, huniq⟩

end MathlibExt.Physics
