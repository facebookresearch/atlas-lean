/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Coordinates with respect to a maximal-determinant column selection

Let `y 0, …, y (n-1)` be vectors in `ℝ^d` and choose `d` of them, `y (j 0), …, y (j (d-1))`, maximizing
`|det|` among all such choices, assuming some choice is nonsingular. Then the selected columns form a
basis and every `y i` has coordinates of absolute value at most `1` in it (Cramer's rule).

## Main declarations

* `Matrix.abs_inv_mulVec_le_one_of_isMaxOn_abs_det`
-/

@[expose] public section

open Matrix

namespace Matrix

/-- If the columns `y ∘ j` maximize `|det|` among all `d`-column selections and some selection is
nonsingular, then `M (M⁻¹ y i) = y i` and `|(M⁻¹ y i) k| ≤ 1` for the matrix `M` with columns `y ∘ j`. -/
theorem abs_inv_mulVec_le_one_of_isMaxOn_abs_det {d n : ℕ} [DecidableEq (Fin d)]
    (y : Fin n → Fin d → ℝ) (j : Fin d → Fin n)
    (hfull : ∃ f : Fin d → Fin n,
      IsUnit (Matrix.det (fun r c => y (f c) r : Matrix (Fin d) (Fin d) ℝ)))
    (hmax : ∀ f : Fin d → Fin n,
      |Matrix.det (fun r c => y (f c) r : Matrix (Fin d) (Fin d) ℝ)|
        ≤ |Matrix.det (fun r c => y (j c) r : Matrix (Fin d) (Fin d) ℝ)|) :
    let M : Matrix (Fin d) (Fin d) ℝ := (fun r c => y (j c) r)
    ∀ i : Fin n,
      M.mulVec (M⁻¹.mulVec (y i)) = y i ∧
        ∀ k : Fin d, |(M⁻¹.mulVec (y i)) k| ≤ 1 := by
  intro M i
  have hdet_ne_zero : M.det ≠ 0 := by
    obtain ⟨f, hf⟩ := hfull
    have h1 := hmax f
    exact abs_pos.mp (lt_of_lt_of_le (abs_pos.mpr (IsUnit.ne_zero hf)) h1)
  have hM_isUnit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet_ne_zero
  constructor
  · rw [mulVec_mulVec, mul_nonsing_inv M hM_isUnit, one_mulVec]
  · intro k
    have cramer_eq : M.det • (M⁻¹.mulVec (y i)) = cramer M (y i) :=
      det_smul_inv_mulVec_eq_cramer M (y i) hM_isUnit
    have coord_eq : (M⁻¹.mulVec (y i)) k = (cramer M (y i) k) / M.det := by
      have h := congr_fun cramer_eq k
      simp only [Pi.smul_apply, smul_eq_mul] at h
      field_simp at h ⊢
      linarith
    rw [coord_eq]
    rw [cramer_apply]
    rw [abs_div]
    apply div_le_one_of_le₀
    · have matrix_eq : M.updateCol k (y i) =
          (fun r c => y (Function.update j k i c) r : Matrix (Fin d) (Fin d) ℝ) := by
        ext a b
        simp only [updateCol, of_apply, Function.update_apply]
        split_ifs with h
        · subst h; rfl
        · rfl
      rw [matrix_eq]
      exact hmax (Function.update j k i)
    · exact abs_nonneg _

end Matrix
