/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.WeightedAffinePoA
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the price of anarchy of weighted affine congestion games

* The smoothness parameters satisfy `λ / (1 - μ) = (3 + √5)/2`, which is `φ²` and lies strictly
  between `5/2` and `3`.
* The theorem applies to the tight instance itself, with slopes `1` and `0` and intercepts `0`:
  its pure Nash equilibrium of all two-arc paths costs at most `(3 + √5)/2` times the optimum.
* The bound `(3 + √5)/2` is attained there, and with unit weights the same profiles give `5/2`,
  which the unit-weight bound also allows.
* In the tight instance with weights `φ, φ, 1, 1`, the profile in which only the first player uses
  its arc is not a pure Nash equilibrium: the fourth player pays `2φ + 1` on its two-arc path and
  would pay `1` on its arc.
-/

open Real MathlibExt.GameTheory.PotentialGame
open scoped NNReal
open MathlibExt.GameTheory.WeightedAffinePoA

namespace MathlibExtTest.GameTheory.WeightedAffinePoA

example : smoothLambda / (1 - smoothMu) = goldenRatio ^ 2 := by
  rw [smoothLambda_div, goldenRatio_sq]
  ring

example : (5 : ℝ) / 2 < (3 + √5) / 2 ∧ (3 + √5) / 2 < 3 := by
  have h5 : (2 : ℝ) < √5 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h6 : √5 < (3 : ℝ) := by
    rw [show (3 : ℝ) = √9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  constructor <;> linarith

-- The general bound, applied to the tight instance.
example : aaeGame.weightedSocialCost (aaeWeight goldenWeight) aaeLatency aaeTwoHop ≤
    (3 + √5) / 2 * aaeGame.weightedSocialCost (aaeWeight goldenWeight) aaeLatency aaeDirect := by
  refine (weighted_affine_priceOfAnarchy aaeGame (aaeWeight goldenWeight) (a := aaeSlope)
    (b := fun _ => 0) (fun e => by cases e <;> simp [aaeSlope]) (fun _ => le_rfl)
    (fun e x => by simp [aaeLatency])).2.1 aaeTwoHop isPureNash_aaeTwoHop_golden aaeDirect

-- The bound is attained there.
example : aaeGame.weightedSocialCost (aaeWeight goldenWeight) aaeLatency aaeTwoHop =
    (3 + √5) / 2 * aaeGame.weightedSocialCost (aaeWeight goldenWeight) aaeLatency aaeDirect :=
  aaeSocialCost_twoHop_eq_golden

-- With unit weights the same profile costs `5/2` times the optimum.
example : aaeGame.weightedSocialCost (aaeWeight 1) aaeLatency aaeTwoHop =
    5 / 2 * aaeGame.weightedSocialCost (aaeWeight 1) aaeLatency aaeDirect :=
  aaeSocialCost_twoHop_eq_one

-- The unit-weight bound `5/2`, applied to the tight instance with unit weights, is attained.
example : aaeGame.weightedSocialCost (aaeWeight 1) aaeLatency aaeTwoHop ≤
    5 / 2 * aaeGame.weightedSocialCost (aaeWeight 1) aaeLatency aaeDirect := by
  have hw : aaeWeight 1 = fun _ => 1 := by
    funext i
    fin_cases i <;> rfl
  have hne := isPureNash_aaeTwoHop_one
  rw [hw] at hne ⊢
  exact weightedSocialCost_one_le_of_isPureNash aaeGame (latency := aaeLatency) (a := aaeSlope)
    (b := fun _ => 0) (fun e => by cases e <;> simp [aaeSlope]) (fun _ => le_rfl)
    (fun e x => by simp [aaeLatency]) hne aaeDirect

-- A single deviation from all two-arc paths is not a pure Nash equilibrium.
example : ¬IsPureNash (aaeGame.weightedCost (aaeWeight goldenWeight) aaeLatency)
    (Function.update aaeTwoHop 0 false) := by
  intro h
  have h3 := h 3 false
  have hg : ((goldenWeight : ℝ≥0) : ℝ) = goldenRatio := rfl
  simp only [CongestionGame.weightedCost, CongestionGame.weightedLoad_eq_sum_ite,
    Fin.sum_univ_four, Function.update, aaeGame, aaeRoute, aaeTwoHop, aaeWeight, aaeLatency,
    aaeSlope] at h3
  norm_num [Finset.sum_insert, Finset.mem_singleton, hg] at h3
  linarith [Real.sqrt_nonneg 5]

end MathlibExtTest.GameTheory.WeightedAffinePoA
