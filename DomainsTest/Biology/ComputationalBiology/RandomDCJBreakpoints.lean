/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.RandomDCJBreakpoints
import Mathlib.Tactic.NormNum

/-!
# Tests for expected breakpoints after random DCJ operations
-/

open Domains.Biology.ComputationalBiology.RandomDCJBreakpoints
open Domains.Biology.ComputationalBiology.RandomDCJBreakpoints.AugmentedGenome Finset

/-- The augmented genome on `Fin 6` with adjacencies `{0, 1}`, `{2, 3}` and `{4, 5}`. -/
def G₀ : AugmentedGenome (Fin 6) where
  partner := ![1, 0, 3, 2, 5, 4]
  partner_partner := by decide
  partner_ne := by decide

/-! The DCJ joining `0` to `2` replaces `{0, 1}` and `{2, 3}` by `{0, 2}` and `{1, 3}`. -/

example : (G₀.dcj 0 2).partner 0 = 2 := by decide
example : (G₀.dcj 0 2).partner 1 = 3 := by decide
example : (G₀.dcj 0 2).partner 4 = 5 := by decide
example : IsDCJ G₀ (G₀.dcj 0 2) := by decide

/-! Joining `0` to its own partner is no DCJ: `dcj` then leaves the genome as it is. -/

example : G₀.dcj 0 1 = G₀ := by decide
example : ¬ IsDCJ G₀ G₀ := by decide

/-! The four ordered pairs `(0, 2)`, `(2, 0)`, `(1, 3)` and `(3, 1)` give the same DCJ, and
`(0, 3)` gives the other way to rejoin `{0, 1}` and `{2, 3}`. -/

example : G₀.dcj 2 0 = G₀.dcj 0 2 ∧ G₀.dcj 1 3 = G₀.dcj 0 2 ∧ G₀.dcj 3 1 = G₀.dcj 0 2 := by
  decide
example : G₀.dcj 0 3 ≠ G₀.dcj 0 2 := by decide

/-! `G₀` has `3` adjacencies, `24` ordered pairs of distinct non-adjacent vertices, and is one DCJ
away from `3 · 2 = 6` augmented genomes. -/

example : G₀.adjacencies.card = 3 := by decide
example : G₀.moves.card = 24 := by decide
example : (univ.filter (IsDCJ G₀)).card = 6 := card_filter_isDCJ G₀ (n := 3) rfl

/-! Breakpoints of `G₀` with respect to the genome after the DCJ joining `0` to `2`: its two cut
adjacencies; with only `{0, 1}` observed, one. -/

example : numBreakpoints G₀.adjacencies (G₀.dcj 0 2) = 2 := by decide
example : numBreakpoints {s(0, 1)} (G₀.dcj 0 2) = 1 := by decide
example : numBreakpoints {s(4, 5)} (G₀.dcj 0 2) = 0 := by decide

/-! Theorem 1 for `n = 3` and `a = 3`: after one random DCJ, `E[B_1] = 3 · 4/5 · (1 - 1/6) = 2`;
after two, `E[B_2] = 3 · 4/5 · (1 - 1/36) = 7/3`. -/

example : (G₀.randomDCJLaw 1).expect (fun H => (numBreakpoints G₀.adjacencies H : ℝ)) = 2 := by
  rw [(expected_breakpoints_random_dcj (n := 3) rfl (by norm_num) G₀ _ subset_rfl).2.1 1,
    show G₀.adjacencies.card = 3 by decide]
  norm_num

example : (G₀.randomDCJLaw 2).expect (fun H => (numBreakpoints G₀.adjacencies H : ℝ)) =
    7 / 3 := by
  rw [(expected_breakpoints_random_dcj (n := 3) rfl (by norm_num) G₀ _ subset_rfl).2.1 2,
    show G₀.adjacencies.card = 3 by decide]
  norm_num

/-! The estimator gives back `k = 2` from `E[B_2]`. -/

example : Real.log (1 - (G₀.randomDCJLaw 2).expect
      (fun H => (numBreakpoints G₀.adjacencies H : ℝ)) * (2 * 3 - 1) / (3 * (2 * 3 - 2))) /
    Real.log (1 - 1 / ((3 : ℝ) - 1) - 1 / 3) = 2 := by
  have h := ((expected_breakpoints_random_dcj (n := 3) rfl (by norm_num) G₀ _ subset_rfl).2.2.1
    le_rfl (by decide)).1 2
  rwa [show G₀.adjacencies.card = 3 by decide, Nat.cast_ofNat] at h

/-! Two binary sites, both flipped once in two flips with probability `1/2`: one difference on
average after one flip and after two. -/

example : (randomFlips (fun _ : Fin 2 => false) 1).expect
    (fun T => (hammingDist (fun _ : Fin 2 => false) T : ℝ)) = 1 := by
  rw [expect_randomFlips_hammingDist]
  norm_num

example : (randomFlips (fun _ : Fin 2 => false) 2).expect
    (fun T => (hammingDist (fun _ : Fin 2 => false) T : ℝ)) = 1 := by
  rw [expect_randomFlips_hammingDist]
  norm_num

/-! One binary site differs from its start after `k` flips exactly when `k` is odd. -/

example : (randomFlips (fun _ : Fin 1 => true) 3).expect
    (fun T => (hammingDist (fun _ : Fin 1 => true) T : ℝ)) = 1 := by
  rw [expect_randomFlips_hammingDist]
  norm_num
