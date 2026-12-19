/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CoinDoublingBallot
import Mathlib.Tactic

/-!
# Tests of the capped ballot walk

Two words in the same terminal layer have different decisions; the ordering of steps matters.
Independent low-cap computations check the response, its first extra return at four flips,
and the location and value of the worst error.
-/

namespace MathlibExtTest.CoinDoublingBallot

open ProbabilityTheory.BallotDoubling Finset

-- Down-up-down returns to zero; down-down-up never returns. Both end below zero.
example : accepts ![true, false, true] ∧ ¬ accepts ![true, true, false] := by decide

example : ¬ accepts (fun i : Fin 0 ↦ Fin.elim0 i) := by decide

-- Four flips with exactly two up-steps always hit, even when only the last flip returns to zero.
example : ((univ.filter (fun w : Fin 4 → Bool ↦ (univ.filter fun i ↦ w i = false).card = 2)).filter
    accepts).card = 6 := by decide

-- At depth five, of the ten words with two up-steps only eight hit.
example : ((univ.filter (fun w : Fin 5 → Bool ↦ (univ.filter fun i ↦ w i = false).card = 2)).filter
    accepts).card = 8 := by
  have h := accepted_layer_count 5 2 (by decide)
  norm_num [Nat.choose] at h; omega

private lemma three (p : unitInterval) : response 3 p = 2 * (p : ℝ) - (p : ℝ) ^ 2 := by
  rw [response_eq_bernstein 3 (by decide)]; norm_num [sum_range_succ, Nat.choose]; ring

-- The first new successful path after three flips is down-down-up-up.
example (p : unitInterval) : response 4 p - response 3 p = (p : ℝ) ^ 2 * (1 - (p : ℝ)) ^ 2 := by
  rw [three, response_eq_bernstein 4 (by decide)]; norm_num [sum_range_succ, Nat.choose]; ring

example (p : unitInterval) (h : (p : ℝ) = 1 / 4) :
    response 4 p = 121 / 256 ∧ 2 * (p : ℝ) - response 4 p = 7 / 256 := by
  rw [response_eq_bernstein 4 (by decide)]; norm_num [sum_range_succ, Nat.choose, h]

-- The five-flip uniform error is exactly 3/16, attained at the fair coin only.
example (p : unitInterval) :
    min (2 * (p : ℝ)) 1 - response 5 p ≤ 3 / 16 ∧
      (min (2 * (p : ℝ)) 1 - response 5 p = 3 / 16 ↔ (p : ℝ) = 1 / 2) := by
  by_cases fair : (p : ℝ) = 1 / 2
  · have h := fair_error 4 p fair
    norm_num [Nat.choose] at h; rw [show 2 * (p : ℝ) = 1 by rw [fair]; norm_num, min_self, h]
    norm_num [fair]
  · have h := worst_bias 4 p fair
    norm_num [Nat.choose] at h; exact ⟨h.le, iff_of_false h.ne fair⟩

end MathlibExtTest.CoinDoublingBallot
