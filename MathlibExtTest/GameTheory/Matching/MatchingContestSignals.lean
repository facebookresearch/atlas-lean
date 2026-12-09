/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.MatchingContestSignals
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the separating equilibrium of the matching contest

With the uniform distribution on `[0, 1]` (`F(x) = x` and `f = 1` there):

* the densities `f_(1,2)(x) = 2 (1 - x)` and `f_(2,2)(x) = 2 x` of the lowest and the highest
  of two draws, and the rank probabilities `rankProb 3 2 p = 2 p (1 - p)`;
* for `n = 2` and the expected order statistics `E Y_(1,2) = 1/3`, `E Y_(2,2) = 2/3` of two
  uniform draws, the signalling function is `β(x) = x² / 6`, and the expected partner is
  `Q(z) = (1 + z) / 3`, so `x Q(x) - ∫_0^x Q = x² / 6` as well;
* in that example, a man of type `x` who behaves as type `z` earns `x (1 + z) / 3 - z² / 6`,
  which is largest at `z = x`, and a signal `b > β(1) = 1/6`, which wins the better woman, earns
  `2 x / 3 - b`, which is less than the equilibrium payoff;
* the equilibrium theorem gives the Bayes–Nash conditions of `IsBayesNashContest`.
-/

namespace MathlibExtTest.GameTheory.Matching.MatchingContestSignals

open MathlibExt.GameTheory.Matching.MatchingContest Finset

example (x : ℝ) : orderStatDensity (fun t => t) (fun _ => 1) 2 1 x = 2 * (1 - x) := by
  simp [orderStatDensity]

example (x : ℝ) : orderStatDensity (fun t => t) (fun _ => 1) 2 2 x = 2 * x := by
  simp [orderStatDensity]

example (p : ℝ) : rankProb 3 2 p = 2 * p * (1 - p) := by
  norm_num [rankProb]

-- The expected order statistics of two uniform draws, as a function of the rank.
private noncomputable def eY : ℕ → ℝ := fun i => if i = 1 then 1 / 3 else if i = 2 then 2 / 3 else 0

example (x : ℝ) : signal (fun t => t) (fun _ => 1) eY 2 x = x ^ 2 / 6 := by
  simp only [signal, show (2 : ℕ) - 1 = 1 from rfl, Icc_self, sum_singleton, orderStatDensity,
    eY]
  norm_num [integral_id, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
  ring

example (z : ℝ) : expectedPartner (fun t => t) eY 2 z = (1 + z) / 3 := by
  simp only [expectedPartner, rankProb, eY]
  rw [show Icc 1 2 = {1, 2} by decide, sum_pair (by norm_num)]
  norm_num
  ring

example (x : ℝ) : x * ((1 + x) / 3) - ∫ s in (0 : ℝ)..x, (1 + s) / 3 = x ^ 2 / 6 := by
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add intervalIntegrable_const
    intervalIntegral.intervalIntegrable_id, integral_id, intervalIntegral.integral_const]
  simp
  ring

example (x z : ℝ) : x * ((1 + z) / 3) - z ^ 2 / 6 ≤ x * ((1 + x) / 3) - x ^ 2 / 6 := by
  nlinarith [sq_nonneg (x - z)]

example (x b : ℝ) (hb : 1 / 6 < b) : x * (2 / 3) - b < x * ((1 + x) / 3) - x ^ 2 / 6 := by
  nlinarith [sq_nonneg (x - 1)]

example (C : AdmissibleMatchingContest) (hk : C.val.k = C.val.n) (hn : 2 ≤ C.val.n) :
    IsBayesNashContest C.val
      (signal C.val.F C.val.f (expectedOrderStat C.val.G.measure C.val.n) C.val.n)
      (signal C.val.G C.val.g (expectedOrderStat C.val.F.measure C.val.n) C.val.n) :=
  ((matchingContest.2 C _ _).1 (separatingEquilibrium C hk hn).2.2).1

end MathlibExtTest.GameTheory.Matching.MatchingContestSignals
