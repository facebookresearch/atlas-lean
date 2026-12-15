/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ReactionStepFlags
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

open Set
open scoped NNReal

namespace ProbabilityTheory.ReactionTimeChange.Test

open WantedExt.Biology.LocalCommonReactionPathWanted

-- A step at the right endpoint of a cell must be matched, not discarded.
example :
    let X (t : ℝ≥0) : ℤ := if t < 1 then 0 else 1
    let Y (t : ℝ≥0) : ℤ := if t < 1 / 2 then 0 else 1
    X 1 = Y (1 / 2) := by
  let s (n : ℕ) : ℝ≥0 := n
  let X (t : ℝ≥0) : ℤ := if t < 1 then 0 else 1
  let Y (t : ℝ≥0) : ℤ := if t < 1 / 2 then 0 else 1
  change X 1 = Y (1 / 2)
  refine eq_of_matching_step_flags s X Y (fun _ ↦ 1) (fun _ ↦ 1 / 2)
    (show Monotone s from fun a b h ↦ by
      change (a : ℝ≥0) ≤ (b : ℝ≥0)
      exact_mod_cast h) (K := 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro m hm
    interval_cases m <;> norm_num [X, Y, s]
  · intro m hm
    have he : m = 0 := by omega
    subst m
    exact ⟨by norm_num [s], by norm_num [s]⟩
  · intro m hm
    have he : m = 0 := by omega
    subst m
    exact ⟨by norm_num [s], by norm_num [s]⟩
  · intro m hm t _
    have he : m = 0 := by omega
    subst m
    norm_num [s, X]
  · intro m hm t _
    have he : m = 0 := by omega
    subst m
    norm_num [s, Y]
  · exact ⟨by norm_num [s], by norm_num [s]⟩
  · exact ⟨by norm_num [s], by norm_num [s]⟩
  · intro m _ _
    exact iff_of_true le_rfl le_rfl

end ProbabilityTheory.ReactionTimeChange.Test
