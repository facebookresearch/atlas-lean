/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.StarDiscrepancy
import Mathlib.Data.Finset.Filter
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for half-open boxes and repeated sample points -/

namespace MathlibExt.Analysis.StarDiscrepancy

private def zeroPoint : Unit → unitInterval := fun _ => ⟨0, le_rfl, zero_le_one⟩
private def onePoint : Unit → unitInterval := fun _ => ⟨1, zero_le_one, le_rfl⟩
private def sample : Fin 3 → Unit → unitInterval := fun j => if j = 2 then onePoint else zeroPoint

private theorem zero_inside : zeroPoint ∈ anchoredBox onePoint := fun _ => zero_lt_one
private theorem one_outside : onePoint ∉ anchoredBox onePoint := fun h => lt_irrefl _ (h ())

-- Two of the three indices hit, not one of the two distinct values.
example : localDiscrepancy sample onePoint = -(1 / 3 : ℝ) := by
  classical
  have h : (Finset.univ.filter fun j => sample j ∈ anchoredBox onePoint) = {0, 1} := by
    ext j
    fin_cases j <;> simp [sample, zero_inside, one_outside]
  rw [localDiscrepancy, h]
  norm_num [onePoint]

-- The upper endpoint is excluded even at corner one.
private theorem top_local : localDiscrepancy (fun _ : Fin 2 => onePoint) onePoint = -1 := by
  classical
  rw [localDiscrepancy, Finset.filter_false_of_mem (fun _ _ => one_outside)]
  norm_num [onePoint]

example : starDiscrepancy (fun _ : Fin 2 => onePoint) = 1 := by
  apply le_antisymm (starDiscrepancy_mem_Icc _).2
  simpa [top_local] using abs_localDiscrepancy_le_star (fun _ : Fin 2 => onePoint) onePoint

-- Neither definition admits a zero-size sample.
example : True := by
  fail_if_success
    have _ := localDiscrepancy (fun _ : Empty => onePoint) onePoint
  fail_if_success
    have _ := starDiscrepancy (fun _ : Empty => onePoint)
  trivial

end MathlibExt.Analysis.StarDiscrepancy
