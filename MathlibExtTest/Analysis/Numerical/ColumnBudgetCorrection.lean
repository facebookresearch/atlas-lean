/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.ColumnBudgetCorrection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.Analysis.Numerical

open MathlibExt.Analysis.Numerical Matrix

-- One row must gain at least three, the other must lose at least one.
-- To preserve the total, the loss must actually reach three. The two input entries
-- have opposite signs, so both contribute to the available budget.
example (r : ℝ) (hr : 0 ≤ r) :
    (∃ E : Matrix Bool Bool ℝ, (∀ j, (∑ i, E i j) = 0 ∧ (∑ i, |E i j|) ≤ r) ∧
      ∀ i, (if i then (3 : ℝ) else -5) ≤ (E *ᵥ (fun j => if j then 2 else -1)) i ∧
        (E *ᵥ (fun j => if j then 2 else -1)) i ≤ (if i then 4 else -1)) ↔ 2 ≤ r := by
  rw [exists_column_correction_iff (fun j : Bool => if j then 2 else -1) (fun _ => r)
    (fun _ => hr) (fun i : Bool => if i then 3 else -5) (fun i => if i then 4 else -1)
    (by intro i; cases i <;> norm_num)]
  norm_num [Fintype.sum_bool]
  constructor <;> intro h <;> linarith

-- No choice of nonnegative column budgets can change the output on a zero input.
example {I J : Type*} [Fintype I] [Fintype J] (c : J → ℝ) (hc : ∀ j, 0 ≤ c j) (z : I → ℝ) :
    (∃ E : Matrix I J ℝ, (∀ j, (∑ i, E i j) = 0 ∧ (∑ i, |E i j|) ≤ c j) ∧ E *ᵥ 0 = z) ↔
    z = 0 := by
  constructor
  · rintro ⟨E, _, rfl⟩
    exact mulVec_zero E
  · rintro rfl
    exact (column_correction_output_iff 0 c hc 0).mpr (by simp)

end MathlibExtTest.Analysis.Numerical
