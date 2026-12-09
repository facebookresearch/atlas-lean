/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.ErdosProblem119
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-!
# Erdős Problem 119 on two unit-circle sequences

For the constant unit-circle sequence `1`, the sup norms are `2 ^ n`.
The three corollaries exercise the limsup, infinitely frequent polynomial growth, and
summed-growth assertions on this sequence, and then on the non-constant sequence whose roots
alternate between `1` and `-1`.
-/

namespace MathlibExtTest.Analysis.ErdosProblem119

open Filter Finset MathlibExt.Analysis.ErdosProblem119Wanted

private theorem constant_M (n : ℕ) : M (fun _ => 1) n = (2 : ℝ) ^ n := by
  have hbound (w : ℂ) (hw : ‖w‖ = 1) : ‖p (fun _ => 1) n w‖ ≤ (2 : ℝ) ^ n := by
    simp only [p, prod_const, card_range, norm_pow]
    have h : ‖w - 1‖ ≤ (2 : ℝ) := by
      calc
        ‖w - 1‖ ≤ ‖w‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by norm_num [hw]
    gcongr
  have hbdd : BddAbove {‖p (fun _ => 1) n w‖ | (w : ℂ) (_ : ‖w‖ = 1)} := by
    refine ⟨2 ^ n, ?_⟩
    rintro y ⟨w, hw, rfl⟩
    exact hbound w hw
  apply le_antisymm
  · apply csSup_le
    · exact ⟨‖p (fun _ => 1) n 1‖, 1, by simp, rfl⟩
    · rintro y ⟨w, hw, rfl⟩
      exact hbound w hw
  · have h := le_csSup hbdd (show ‖p (fun _ => 1) n (-1)‖ ∈
        {‖p (fun _ => 1) n w‖ | (w : ℂ) (_ : ‖w‖ = 1)} from
          ⟨-1, by simp, rfl⟩)
    have he : ‖p (fun _ => 1) n (-1)‖ = (2 : ℝ) ^ n := by
      simp only [p, prod_const, card_range, norm_pow]
      norm_num
    rw [he] at h
    exact h

example : atTop.limsup (fun n => (((2 : ℝ) ^ n : ℝ) : EReal)) = ⊤ := by
  simpa only [constant_M] using conjecture_holds.1 (fun _ => 1) (by intro i; simp)

example : ∃ (c : ℝ) (_hc : 0 < c), Infinite {n : ℕ | (2 : ℝ) ^ n > (n : ℝ) ^ c} := by
  simpa only [constant_M] using conjecture_holds.2.1 (fun _ => 1) (by intro i; simp)

example : ∃ (c : ℝ) (_hc : 0 < c), ∀ᶠ n in atTop,
    ∑ k ∈ range n, (2 : ℝ) ^ k > (n : ℝ) ^ (1 + c) := by
  simpa only [constant_M] using conjecture_holds.2.2 (fun _ => 1) (by intro i; simp)

-- A non-constant unit-circle sequence: the roots alternate between `1` and `-1`.
private noncomputable def alternating (i : ℕ) : ℂ := (-1) ^ i

private theorem norm_alternating (i : ℕ) : ‖alternating i‖ = 1 := by
  simp [alternating]

-- Its degree-two polynomial is `w ^ 2 - 1`, so the roots are not all equal.
example (w : ℂ) : p alternating 2 w = w ^ 2 - 1 := by
  simp [p, alternating, prod_range_succ]
  ring

example : atTop.limsup (fun n => (M alternating n : EReal)) = ⊤ :=
  conjecture_holds.1 alternating norm_alternating

example : ∃ (c : ℝ) (_hc : c > 0), Infinite {n : ℕ | M alternating n > n ^ c} :=
  conjecture_holds.2.1 alternating norm_alternating

example : ∃ (c : ℝ) (_hc : c > 0), ∀ᶠ n in atTop,
    ∑ k ∈ range n, M alternating k > n ^ (1 + c) :=
  conjecture_holds.2.2 alternating norm_alternating

end MathlibExtTest.Analysis.ErdosProblem119
