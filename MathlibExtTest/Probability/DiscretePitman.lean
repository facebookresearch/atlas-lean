/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.DiscretePitman
import Mathlib.Tactic

/-! # Running maxima, filtering, and identifiability for Pitman's transform -/

noncomputable section
open ProbabilityTheory.Pitman Step Finset
open scoped NNReal ENNReal
namespace MathlibExtTest.Probability.DiscretePitman

-- Repeated visits to a maximum and a holding step: the same raw word ends at different
-- observed positions depending on whether the barrier was reached.
example : let w := [up, up, down, up, hold, down]
    position (transform 0 w).1 = 3 ∧ (transform 0 w).2 = 1 ∧
    position (transform 3 w).1 = -1 ∧ (transform 3 w).2 = 2 := by
  intro w
  have a := transform_position 0 w; have b := transform_position 3 w
  dsimp only [w] at *; norm_num [position, peak] at a b; omega

local macro "prob_num" : tactic => `(tactic|
  (apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).1
   simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul,
     ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_pow]
   norm_num))

private def biased : PMF Step := PMF.ofFinset
  (fun s ↦ if s = down then 1 / 2 else 1 / 4) {up, hold, down}
  (by norm_num [Finset.sum_insert]; prob_num) (fun s h ↦ by cases s <;> simp at h)

private lemma bias : biased down = (2 : ℝ≥0) * biased up := by norm_num [biased]; prob_num

-- With down:up odds 2, start at height 1. The observed down-up-hold history returns to 1,
-- with probability 1/32. Its two possible terminal drawdowns have masses 1/96 and 1/48.
example : let w := [down, up, hold]
    historyMass biased (barrier 2 1) w = 1 / 32 ∧
    joint biased (barrier 2 1) 3 (w, 0) = 1 / 96 ∧
    joint biased (barrier 2 1) 3 (w, 1) = 1 / 48 := by
  intro w
  have hw : finish 1 w = some 1 := by decide
  obtain ⟨m, j⟩ := history_and_drawdown biased 2 bias hw
  have h0 := j 0; have h1 := j 1
  have m' : historyMass biased (barrier 2 1) w = 1 / 32 := m.trans (by
    norm_num [weight, w, biased, Finset.sum_range_succ]; prob_num)
  rw [m', barrier_apply] at h0 h1
  exact ⟨m', h0.trans (by norm_num [Finset.sum_range_succ]; prob_num),
    h1.trans (by norm_num [Finset.sum_range_succ]; prob_num)⟩

-- A transformed walk at zero cannot step down; with the same bias it can hold, so the up
-- probability at the boundary is 3/4 rather than one.
example : historyMass biased (barrier 2 0) [down] = 0 ∧
    historyMass biased (barrier 2 0) [up] = 3 / 4 := by
  have start : finish 0 [] = some 0 := by decide
  have m := (history_and_drawdown biased 2 bias start).1
  norm_num [weight, Finset.sum_range_succ] at m
  have d := history_snoc biased 2 bias start down; have u := history_snoc biased 2 bias start up
  rw [m] at d u
  exact ⟨d.trans (by norm_num [finish]), u.trans (by
    norm_num [finish, Finset.sum_range_succ, biased]; prob_num)⟩

-- Two successive downward outputs identify mass above level one: barriers 1 and 2
-- give probabilities 0 and (1/4)^2, even though either allows the first downward output.
example : historyMass biased (PMF.pure 1) [down, down] = 0 ∧
    historyMass biased (PMF.pure 2) [down, down] = 1 / 16 := by
  change historyMass biased (PMF.pure 1) (List.replicate 2 down) = 0 ∧
    historyMass biased (PMF.pure 2) (List.replicate 2 down) = 1 / 16
  rw [historyMass_replicate_down, historyMass_replicate_down]
  have z : (∑' i : ℕ, PMF.pure 1 (i + 2)) = 0 := by
    simp [PMF.pure_apply, show ∀ i : ℕ, i + 2 ≠ 1 by omega]
  have o : (∑' i : ℕ, PMF.pure 2 (i + 2)) = 1 := by simp [PMF.pure_apply]
  rw [z, o]; norm_num [biased]; prob_num

end MathlibExtTest.Probability.DiscretePitman
