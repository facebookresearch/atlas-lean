/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.NegativeDefiniteHurwitz
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tests for the Hurwitz criterion from a negative definite quadratic form

* `!![-1, 1; -1, -1]` is not symmetric, and `x ⬝ᵥ A *ᵥ x = -x₀² - x₁²`, so it is Hurwitz.
* `!![-2, 1; 1, -1]` is symmetric with `x ⬝ᵥ A *ᵥ x = -(x₀ - x₁)² - x₀²`, so it is Hurwitz.
-/

@[expose] public section

namespace MathlibExtTest.LinearAlgebra.Matrix.NegativeDefiniteHurwitz

open _root_.Matrix

/-- A two-dimensional vector with a nonzero coordinate. -/
private theorem exists_ne_zero {x : Fin 2 → ℝ} (hx : x ≠ 0) : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
  by_contra! h
  apply hx
  funext i
  fin_cases i
  · exact h.1
  · exact h.2

/-- A rotation-dilation `!![-1, 1; -1, -1]`, which is not symmetric, is Hurwitz. -/
example : (!![-1, 1; -1, -1] : Matrix (Fin 2) (Fin 2) ℝ).IsHurwitz := by
  apply isHurwitz_of_dotProduct_mulVec_neg
  intro x hx
  have hq : x ⬝ᵥ !![-1, 1; -1, -1] *ᵥ x = -(x 0 ^ 2) - x 1 ^ 2 := by
    simp [dotProduct, mulVec, Fin.sum_univ_two]
    ring
  rw [hq]
  rcases exists_ne_zero hx with h | h
  · have := pow_pos (abs_pos.mpr h) 2
    rw [sq_abs] at this
    nlinarith [sq_nonneg (x 1)]
  · have := pow_pos (abs_pos.mpr h) 2
    rw [sq_abs] at this
    nlinarith [sq_nonneg (x 0)]

/-- The symmetric matrix `!![-2, 1; 1, -1]` is Hurwitz. -/
example : (!![-2, 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℝ).IsHurwitz := by
  apply isHurwitz_of_dotProduct_mulVec_neg
  intro x hx
  have hq : x ⬝ᵥ !![-2, 1; 1, -1] *ᵥ x = -(x 0 - x 1) ^ 2 - x 0 ^ 2 := by
    simp [dotProduct, mulVec, Fin.sum_univ_two]
    ring
  rw [hq]
  rcases exists_ne_zero hx with h | h
  · have := pow_pos (abs_pos.mpr h) 2
    rw [sq_abs] at this
    nlinarith [sq_nonneg (x 0 - x 1)]
  · by_cases h0 : x 0 = 0
    · have := pow_pos (abs_pos.mpr h) 2
      rw [sq_abs] at this
      rw [h0]
      nlinarith
    · have := pow_pos (abs_pos.mpr h0) 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg (x 0 - x 1)]

end MathlibExtTest.LinearAlgebra.Matrix.NegativeDefiniteHurwitz
