/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.StarDiscrepancy
import Mathlib.Tactic.NormNum

/-! # Tests for half-open boxes and repeated sample points -/

namespace MathlibExt.Analysis.StarDiscrepancy

private def zeroPoint : Unit → unitInterval := fun _ => ⟨0, le_rfl, zero_le_one⟩
private def onePoint : Unit → unitInterval := fun _ => ⟨1, zero_le_one, le_rfl⟩

-- Both sample indices must count, even though their points are identical.
example : localDiscrepancy (fun _ : Fin 2 => zeroPoint) onePoint = 0 := by
  classical
  have h : zeroPoint ∈ anchoredBox onePoint := by
    intro i
    exact zero_lt_one
  rw [localDiscrepancy, Finset.filter_true_of_mem (fun _ _ => h)]
  norm_num [onePoint] at the upper endpoint is outside the half-open box even with corner one.
private theorem top_local : localDiscrepancy (fun _ : Fin 2 => onePoint) onePoint = -1 := by
  classical
  have h : onePoint ∉ anchoredBox onePoint := fun h => lt_irrefl _ (h ())
  rw [localDiscrepancy, Finset.filter_false_of_mem (fun _ _ => h)]
  norm_num [onePoint]

example : starDiscrepancy (fun _ : Fin 2 => onePoint) = 1 := by
  apply le_antisymm (starDiscrepancy_mem_Icc _).2
  simpa [top_local] using abs_localDiscrepancy_le_star (fun _ : Fin 2 => onePoint) onePoint

end MathlibExt.Analysis.StarDiscrepancy
