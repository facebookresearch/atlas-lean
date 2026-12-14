/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.ColumnSpaceProjection

/-!
# Tests for projections onto a spiked column space

A dense loading vector `γ = (1, 1, 1, 1)` (`p = 4`, `r = 1`) with latent variance `Σ_w = 1`
gives the spiked matrix `S = γ γᵀ`, the all-ones `4 × 4` matrix: its largest eigenvalue is
`τ = 4` (eigenvector `γ`) and its diagonal entries are `M = 1`. The projection onto the column
space of `γ` is `P = S / 4`. For the sparse vector `b = e₀`, `P b = (1/4, 1/4, 1/4, 1/4)`, so
`‖P b‖₂ = 1/2 = √(M / τ) ‖b‖₁`: the ℓ²–ℓ¹ bound holds with equality. Every entry of `P` equals
`M / τ = 1/4`, so the entry bound is attained too, and for the matrix `B = e₀` (a `4 × 1`
coefficient matrix with one nonzero entry) the three Frobenius bounds all equal `1/2`. A vector
orthogonal to `γ` is annihilated, where the bound is strict.
-/

@[expose] public section

open Matrix MathlibExt.Probability.Statistics.LinearModel

namespace MathlibExtTest.LinearAlgebra.Matrix.ColumnSpaceProjection

/-- The dense loading vector `γ = (1, 1, 1, 1)` as a `4 × 1` matrix. -/
def γ : Matrix (Fin 4) (Fin 1) ℝ := of fun _ _ => 1

/-- The latent covariance `Σ_w = 1` (`r = 1`). -/
def Sw : Matrix (Fin 1) (Fin 1) ℝ := 1

theorem isHermitian_Sw : Sw.IsHermitian := isHermitian_one

/-- The all-ones `4 × 4` matrix. -/
def J : Matrix (Fin 4) (Fin 4) ℝ := of fun _ _ => 1

theorem spiked_eq : γ * Sw * γᵀ = J := by
  ext i j
  simp [γ, J, Sw, Matrix.mul_apply]

theorem transpose_mul_self_inv : (γᵀ * γ)⁻¹ = of fun _ _ => (1 / 4 : ℝ) := by
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i
  fin_cases j
  simp [γ, Matrix.mul_apply]

/-- `P = S / 4`: every entry of the projection onto the column space of `γ` is `1/4`. -/
theorem hatMatrix_γ : hatMatrix γ = of fun _ _ => (1 / 4 : ℝ) := by
  rw [hatMatrix, olsMatrix_eq, transpose_mul_self_inv]
  ext i j
  simp [γ, Matrix.mul_apply]

theorem isHermitian_spiked : (γ * Sw * γᵀ).IsHermitian := by
  have h := isHermitian_mul_mul_conjTranspose γ isHermitian_Sw
  rwa [conjTranspose_eq_transpose_of_trivial] at h

/-- The largest eigenvalue of `S` is at least `4`: `S γ = 4 γ`. -/
theorem four_le_sortedEigenvalue :
    (4 : ℝ) ≤ sortedEigenvalue (γ * Sw * γᵀ) (Fintype.card (Fin 1)) := by
  rw [Fintype.card_fin]
  refine le_sortedEigenvalue_one_of_mulVec_eq_smul isHermitian_spiked
    (v := fun _ => 1) (fun h => by simpa using congrFun h 0) ?_
  rw [spiked_eq]
  ext i
  simp [J, mulVec, dotProduct]

theorem diag_le_one : ∀ j, (γ * Sw * γᵀ) j j ≤ 1 := fun j => by
  rw [spiked_eq]
  simp [J]

/-- The hypotheses of the projection bounds are satisfiable: `τ = 4`, `M = 1`. -/
theorem le_one_div_four (i l : Fin 4) : |hatMatrix γ i l| ≤ 1 / 4 :=
  abs_hatMatrix_apply_le isHermitian_Sw (by norm_num : (0 : ℝ) < 4)
    four_le_sortedEigenvalue diag_le_one i l

/-- The entry bound is attained: every entry of `P` is `M / τ = 1/4`. -/
theorem abs_hatMatrix_γ (i l : Fin 4) : |hatMatrix γ i l| = 1 / 4 := by
  simp [hatMatrix_γ]

/-- The sparse vector `e₀`. -/
def e₀ : Fin 4 → ℝ := Pi.single 0 1

theorem hatMatrix_mulVec_e₀ : hatMatrix γ *ᵥ e₀ = fun _ => 1 / 4 := by
  ext i
  simp [hatMatrix_γ, e₀, mulVec, dotProduct, Fin.sum_univ_four]

/-- The ℓ²–ℓ¹ bound `‖P b‖₂ ≤ √(M / τ) ‖b‖₁` for `b = e₀`, from the theorem. -/
theorem bound_e₀ :
    √(∑ i, (hatMatrix γ *ᵥ e₀) i ^ 2) ≤ √(1 / 4) * ∑ i, |e₀ i| :=
  sqrt_sum_sq_hatMatrix_mulVec_le isHermitian_Sw
    (by norm_num : (0 : ℝ) < 4) four_le_sortedEigenvalue diag_le_one e₀

/-- The ℓ²–ℓ¹ bound is attained at `b = e₀`: both sides are `√(1/4) = 1/2`. -/
theorem bound_e₀_eq :
    √(∑ i, (hatMatrix γ *ᵥ e₀) i ^ 2) = √(1 / 4) * ∑ i, |e₀ i| := by
  rw [hatMatrix_mulVec_e₀]
  have hs : ∑ i : Fin 4, (fun _ => (1 / 4 : ℝ)) i ^ 2 = 1 / 4 := by
    simp only [Fin.sum_univ_four]
    norm_num
  have he : ∑ i, |e₀ i| = 1 := by
    simp [e₀, Fin.sum_univ_four]
  rw [hs, he, mul_one]

/-- A vector orthogonal to `γ` is annihilated, and its bound `√(1/4) * 2` is strict. -/
theorem hatMatrix_mulVec_orthogonal :
    hatMatrix γ *ᵥ ![1, -1, 0, 0] = 0 ∧
      √(∑ i, (hatMatrix γ *ᵥ ![1, -1, 0, 0]) i ^ 2) <
        √(1 / 4) * ∑ i, |(![1, -1, 0, 0] : Fin 4 → ℝ) i| := by
  have h : hatMatrix γ *ᵥ ![1, -1, 0, 0] = 0 := by
    ext i
    simp [hatMatrix_γ, mulVec, dotProduct, Fin.sum_univ_four]
  refine ⟨h, ?_⟩
  rw [h]
  simp [Fin.sum_univ_four]

/-- The coefficient matrix `B = e₀` (`4 × 1`, one nonzero entry). -/
def B₀ : Matrix (Fin 4) (Fin 1) ℝ := of fun i _ => e₀ i

theorem hatMatrix_mul_B₀ : hatMatrix γ * B₀ = of fun _ _ => 1 / 4 := by
  ext i j
  simp [hatMatrix_γ, B₀, e₀, Matrix.mul_apply, Fin.sum_univ_four]

/-- The Frobenius bound of Du, Wasserman and Roeder is attained: both sides equal `1/2`. -/
theorem frobenius_B₀ :
    √(∑ i, ∑ j, (hatMatrix γ * B₀) i j ^ 2) = 1 / 2 ∧
      √(Fintype.card (Fin 4) : ℝ) * (1 / 4) * ∑ i, ∑ j, |B₀ i j| = 1 / 2 := by
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hq : √(1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  constructor
  · rw [hatMatrix_mul_B₀]
    have hs : ∑ i : Fin 4, ∑ j : Fin 1,
        (of fun _ _ => (1 / 4 : ℝ) : Matrix (Fin 4) (Fin 1) ℝ) i j ^ 2 = 1 / 4 := by
      simp only [Fin.sum_univ_four, Fin.sum_univ_one, of_apply]
      norm_num
    rw [hs, hq]
  · have he : ∑ i, ∑ j, |B₀ i j| = 1 := by
      simp [B₀, e₀, Fin.sum_univ_four]
    rw [he, Fintype.card_fin, Nat.cast_ofNat, h4]
    norm_num

/-- The Frobenius bound `‖P_Γ B‖_F ≤ √(M / τ) ‖B‖_(1,1)` for `B = e₀`; its right side is
`√(1/4) · 1 = 1/2`, so it is attained. -/
theorem frobenius_B₀_le_entrywise :
    √(∑ i, ∑ j, (hatMatrix γ * B₀) i j ^ 2) ≤ √(1 / 4) * ∑ i, ∑ j, |B₀ i j| :=
  sqrt_sum_sq_hatMatrix_mul_le isHermitian_Sw (by norm_num : (0 : ℝ) < 4)
    four_le_sortedEigenvalue diag_le_one B₀

theorem frobenius_B₀_le :
    √(∑ i, ∑ j, (hatMatrix γ * B₀) i j ^ 2) ≤
      √(Fintype.card (Fin 4) : ℝ) * (1 / 4) * ∑ i, ∑ j, |B₀ i j| :=
  sqrt_sum_sq_hatMatrix_mul_le_sqrt_card isHermitian_Sw
    (by norm_num : (0 : ℝ) < 4) four_le_sortedEigenvalue diag_le_one B₀

/-- The column-norm form `‖P_Γ B‖_F ≤ √(M d / τ) max_ℓ ‖B_ℓ‖₁` for `B = e₀`: `√(1 · 1 / 4) · 1`,
again attained. -/
theorem frobenius_B₀_le_col :
    √(∑ i, ∑ j, (hatMatrix γ * B₀) i j ^ 2) ≤ √(1 * Fintype.card (Fin 1) / 4) * 1 :=
  sqrt_sum_sq_hatMatrix_mul_le_of_forall_le isHermitian_Sw (by norm_num : (0 : ℝ) < 4)
    four_le_sortedEigenvalue diag_le_one B₀ fun ℓ => by
      fin_cases ℓ
      simp [B₀, e₀, Fin.sum_univ_four]

/-- The loading `-γ` gives the same spiked matrix, hence the same projection. -/
theorem hatMatrix_neg_γ : hatMatrix (-γ) = hatMatrix γ := by
  refine (hatMatrix_eq_of_mul_mul_transpose_eq isHermitian_Sw
    isHermitian_Sw (by simp) ?_).symm
  exact (by norm_num : (0 : ℝ) < 4).trans_le four_le_sortedEigenvalue

/-! ### Conventions -/

/-- `λ₀` is not an eigenvalue: `sortedEigenvalue S 0 = 0`. -/
example : sortedEigenvalue J 0 = 0 := by
  simp [sortedEigenvalue]

/-- Beyond the size of the matrix, `sortedEigenvalue S i = 0`. -/
example : sortedEigenvalue J 5 = 0 := by
  simp [sortedEigenvalue]

/-- With a singular Gram matrix the inverse is `0`, and so is the hat matrix. -/
example : hatMatrix (0 : Matrix (Fin 2) (Fin 1) ℝ) = 0 := by
  simp [hatMatrix]

end MathlibExtTest.LinearAlgebra.Matrix.ColumnSpaceProjection
