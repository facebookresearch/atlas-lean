/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.RationalLinearFeasibilityBound
import Mathlib.Tactic

/-!
# Tests for short rational witnesses of integer linear systems

The controls use signed entries, a non-unit denominator forced by the system, a zero column, a
zero row, a repeated row and an empty variable set, and check the explicit bounds.
-/

open Matrix MathlibExt.Analysis.Convex.LPBasic

namespace RationalLinearFeasibilityBoundTest

/-- The magnitude bound fits the bit budget for `n = 3`, `m = 2`, `B = 1`. -/
example : (3 : ℕ).factorial * (2 * 4 ^ 1 + 1) ^ 3 ≤ 2 ^ (3 * (3 + 2 + 2 * 1)) :=
  factorial_mul_pow_le_two_pow 3 2 1

/-! ### A non-unit denominator: `2 x = 1` -/

/-- The single equation `2 x = 1` forces `x = 1/2`, so every witness has denominator `2`, and the
theorem's bound `1! · (1 · 4 + 1) = 5` accommodates it. -/
theorem half_witness :
    ∃ q : Fin 1 → ℚ, 0 ≤ q ∧ q 0 = 1 / 2 ∧ (q 0).den = 2 ∧ (q 0).den ≤ 5 := by
  obtain ⟨q, hq0, hAq, hb⟩ := exists_rat_nonneg_mulVec_eq_abs_le (!![2] : Matrix (Fin 1) (Fin 1) ℤ)
    ![1] 1 (by decide) (by decide) (x := ![1 / 2]) (fun i ↦ by fin_cases i; norm_num)
    (by funext k; fin_cases k; simp [mulVec, dotProduct])
  have h := congrFun hAq 0
  simp [mulVec, dotProduct] at h
  have hq : q 0 = 1 / 2 := by linarith
  refine ⟨q, hq0, hq, by rw [hq]; norm_num, ?_⟩
  simpa using (hb 0).2

/-! ### Signed entries, a zero column and a zero row -/

/-- Rows `[2, -1, 0]` and `[0, 0, 0]` with right-hand side `(1, 0)`: the third column is zero and so
is the second row, and the system has nonnegative real solutions such as `(1, 1, 7)`. -/
def Ad : Matrix (Fin 2) (Fin 3) ℤ := !![2, -1, 0; 0, 0, 0]

def bd : Fin 2 → ℤ := ![1, 0]

theorem degenerate_witness :
    ∃ q : Fin 3 → ℚ, 0 ≤ q ∧ (Ad.map (Int.cast : ℤ → ℚ)) *ᵥ q = (fun k ↦ (bd k : ℚ)) ∧
      ∀ j, (q j).num.natAbs.size ≤ (3 + 2 + 1 + 2) ^ 2 ∧ (q j).den.size ≤ (3 + 2 + 1 + 2) ^ 2 := by
  have := exists_rat_nonneg_mulVec_eq_size_le Ad bd 1 (by decide) (by decide)
    (x := ![1, 1, 7]) (fun i ↦ by fin_cases i <;> norm_num)
    (by funext k; fin_cases k <;> simp [Ad, bd, mulVec, dotProduct, Fin.sum_univ_three]; norm_num)
  simpa using this

/-- Any such witness solves `2 q₀ - q₁ = 1`. -/
example : ∃ q : Fin 3 → ℚ, 0 ≤ q ∧ 2 * q 0 - q 1 = 1 := by
  obtain ⟨q, hq0, hAq, -⟩ := degenerate_witness
  have h := congrFun hAq 0
  simp [Ad, bd, mulVec, dotProduct, Fin.sum_univ_three] at h
  exact ⟨q, hq0, by linarith⟩

/-! ### A repeated row -/

/-- The rank-deficient system with two copies of `x₀ + 3 x₁ = 2` has a witness of bounded size. -/
example : ∃ q : Fin 2 → ℚ, 0 ≤ q ∧
    ((!![1, 3; 1, 3] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℚ)) *ᵥ q =
      (fun k ↦ ((![2, 2] : Fin 2 → ℤ) k : ℚ)) ∧
    ∀ j, (q j).num.natAbs ≤ 2 * (2 * 4 ^ 2 + 1) ^ 2 ∧ (q j).den ≤ 2 * (2 * 4 ^ 2 + 1) ^ 2 := by
  have := exists_rat_nonneg_mulVec_eq_abs_le (!![1, 3; 1, 3] : Matrix (Fin 2) (Fin 2) ℤ) ![2, 2] 2
    (by decide) (by decide) (x := ![2, 0]) (fun i ↦ by fin_cases i <;> norm_num)
    (by funext k; fin_cases k <;> simp [mulVec, dotProduct])
  simpa using this

/-! ### No variables -/

/-- With no columns and right-hand side `0` the empty point is the witness. -/
example : ∃ q : Fin 0 → ℚ, 0 ≤ q ∧
    ((0 : Matrix (Fin 1) (Fin 0) ℤ).map (Int.cast : ℤ → ℚ)) *ᵥ q =
      (fun k ↦ ((0 : Fin 1 → ℤ) k : ℚ)) := by
  obtain ⟨q, hq0, hAq, -⟩ := exists_rat_nonneg_mulVec_eq_abs_le (0 : Matrix (Fin 1) (Fin 0) ℤ) 0 0
    (by decide) (by decide) (x := fun i ↦ i.elim0) (fun i ↦ i.elim0) (by funext k; simp [mulVec])
  exact ⟨q, hq0, hAq⟩

/-! ### Infeasibility is not hidden -/

/-- The zero row with right-hand side `1` has no rational solution, so the feasibility hypothesis
of the theorem cannot be dropped. -/
example : ¬ ∃ q : Fin 1 → ℚ,
    ((0 : Matrix (Fin 1) (Fin 1) ℤ).map (Int.cast : ℤ → ℚ)) *ᵥ q =
      (fun k ↦ ((1 : Fin 1 → ℤ) k : ℚ)) := by
  rintro ⟨q, h⟩
  have := congrFun h 0
  simp [mulVec] at this

end RationalLinearFeasibilityBoundTest
