/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.SummableDistanceIncrements
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Filter Topology BigOperators

private def pulse (n : ℕ) : ℝ := if n = 1 then 1 else 0
private def errorStep (n : ℕ) : ℝ := pulse (n + 1) - pulse n

private theorem pulse_nonneg (n : ℕ) : 0 ≤ pulse n := by
  by_cases h : n = 1 <;> simp [pulse, h]

private theorem pulse_late_zero (n : ℕ) (hn : 2 ≤ n) : pulse n = 0 := by
  have different : n ≠ 1 := by
    intro eq
    subst n
    exact (by decide : ¬ 2 ≤ 1) hn
  simp [pulse, different]

private theorem sum_errorStep (n : ℕ) : (∑ k ∈ Finset.range n, errorStep k) = pulse n := by
  induction n with
  | zero => simp [pulse]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, errorStep]
    linarith

-- The distance first increases and a later error increment is negative.
example : pulse 0 < pulse 1 ∧ errorStep 1 < 0 := by norm_num [pulse, errorStep]

example : Tendsto pulse atTop (𝓝 0) := by
  refine tendsto_of_cofinal_subsequence_of_distance_increments pulse 0 errorStep ?_
    (s := 0) ?_ (fun n ↦ n + 2) ?_ ?_
  · intro n
    simp only [Real.dist_eq, sub_zero, abs_of_nonneg (pulse_nonneg _), errorStep]
    linarith
  · apply (tendsto_congr' (f₁ := fun n ↦ ∑ k ∈ Finset.range n, errorStep k)
      (f₂ := fun _ ↦ (0 : ℝ)) ?_).mpr tendsto_const_nhds
    exact eventually_atTop.mpr ⟨2, fun n hn ↦ (sum_errorStep n).trans (pulse_late_zero n hn)⟩
  · apply tendsto_atTop.mpr
    exact fun N ↦ eventually_atTop.mpr ⟨N, fun n hn ↦ hn.trans (Nat.le_add_right n 2)⟩
  · have h : (fun n : ℕ ↦ pulse (n + 2)) = fun _ ↦ 0 := by
      funext n
      exact pulse_late_zero _ (by simpa only [Nat.add_comm] using Nat.le_add_right 2 n)
    rw [h]
    exact tendsto_const_nhds
