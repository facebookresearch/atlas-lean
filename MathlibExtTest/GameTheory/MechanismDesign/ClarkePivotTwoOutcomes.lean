/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.ClarkePivotTwoOutcomes
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests: welfare-maximizing choice between two alternatives

Ties go to the first alternative, a strict welfare gain selects the second, and the choice
satisfies the hypothesis of the VCG theorem. Without the hypothesis that every alternative is one
of the two, the choice need not maximize welfare.
-/

open MathlibExt.GameTheory.MechanismDesign.VCG

namespace MathlibExtTest.GameTheory.MechanismDesign.ClarkePivotTwoOutcomes

/-- Two agents decide whether to build (`true`) a project; not building is worth `0`. -/
private def project (x y : ℝ) : Fin 2 → Bool → ℝ :=
  fun i a => if a then (if i = 0 then x else y) else 0

private theorem bool_cases (c : Bool) : c = false ∨ c = true := by
  cases c <;> simp

/-- A tie between not building and building goes to the first alternative. -/
example : welfareChoice false true (project 1 (-1)) = false :=
  welfareChoice_eq_left (by norm_num [welfare_fin_two, project])

/-- A strict welfare gain selects the second alternative. -/
example : welfareChoice false true (project 2 (-1)) = true :=
  welfareChoice_eq_right (by norm_num [welfare_fin_two, project])

/-- Swapping the order of the alternatives swaps the tie-break. -/
example : welfareChoice true false (project 1 (-1)) = true :=
  welfareChoice_eq_left (by norm_num [welfare_fin_two, project])

/-- The choice maximizes welfare, so with Clarke pivot payments it is incentive compatible. -/
example :
    IsIncentiveCompatible (ι := Fin 2) (welfareChoice false true)
      (grovesPayment (welfareChoice false true) clarkePivot) :=
  isIncentiveCompatible_clarke (welfare_le_welfareChoice bool_cases)

/-- With build values `2` and `-1`, the project is built and the first agent pays the
externality `1`. -/
example : grovesPayment (welfareChoice false true) clarkePivot (project 2 (-1)) 0 = 1 := by
  rw [grovesPayment_clarke_bool,
    welfareChoice_eq_right (by norm_num [welfare_fin_two, project])]
  norm_num [welfare_fin_two, project]

/-- Without the two-alternative hypothesis the choice can miss a better third alternative. -/
example :
    ¬ ∀ (v : Fin 1 → Fin 3 → ℝ) (c : Fin 3),
        welfare v c ≤ welfare v (welfareChoice 0 1 v) := by
  intro h
  have h2 := h (fun _ c => if c = 2 then 1 else 0) 2
  rw [welfareChoice_eq_left (by simp [welfare])] at h2
  norm_num [welfare] at h2

end MathlibExtTest.GameTheory.MechanismDesign.ClarkePivotTwoOutcomes
