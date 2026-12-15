/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ClockFirstCrossing
import Mathlib.Tactic.NormNum

open Set
open scoped NNReal

namespace ProbabilityTheory.Test

-- A clock may reach its threshold and then stop. Equality at the threshold counts as reaching it.
example : (1 : ℝ≥0) ≤ (fun t : ℝ≥0 ↦ min t 1) 2 := by
  have hcont : Continuous (fun t : ℝ≥0 ↦ min t 1) := continuous_id.min continuous_const
  have hmono : Monotone (fun t : ℝ≥0 ↦ min t 1) := monotone_id.min monotone_const
  apply (clock_threshold_iff_mul (T := 2) (a := 1) (b := 1)
    hcont.continuousOn (hmono.monotoneOn _) ?_).mpr (by norm_num)
  intro t _ h
  have ht : t ≤ 1 := by
    by_contra! ht
    have h1 := h 1 ⟨zero_le, ht⟩
    simp at h1
  rw [min_eq_left ht, one_mul]

end ProbabilityTheory.Test
