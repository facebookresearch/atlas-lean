/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Externalities.VarianSystemReliability
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open MathlibExt.Economics.SystemReliability
open scoped NNReal

/-- Two agents with efforts `1` and `3`. -/
private noncomputable def x13 : Fin 2 → ℝ := ![1, 3]

-- Total effort adds the efforts, weakest link takes the smaller and best shot the larger.
example : Aggregation.totalEffort.eval x13 = 4 := by
  norm_num [Aggregation.eval, x13, Fin.sum_univ_two]

example : Aggregation.weakestLink.eval x13 = 1 := by
  norm_num [Aggregation.eval, x13, Fin.univ_succ, Finset.inf'_insert]

example : Aggregation.bestShot.eval x13 = 3 := by
  norm_num [Aggregation.eval, x13, Fin.univ_succ, Finset.sup'_insert]

/-- The clipped linear reliability `P t = min (max t 0) 1`. -/
private noncomputable def clip (t : ℝ) : ℝ := min (max t 0) 1

private theorem clip_mono : Monotone clip := fun _ _ h =>
  min_le_min_right _ (max_le_max_right _ h)

private theorem clip_mem (t : ℝ) : clip t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩

/-- A weakest-link game of two agents with benefit `2` and unit cost `1`. -/
private noncomputable def weakest : Params (Fin 2) where
  P := clip
  monotone_P := clip_mono
  P_mem_Icc := clip_mem
  agg := .weakestLink
  v _ := 2
  c _ := 1
  v_pos _ := by norm_num
  c_pos _ := by norm_num

-- Under weakest link, agent `0`'s cost at efforts `(1/2, 1)` is
-- `2 * (1 - P (1/2)) + 1/2 = 3/2`: the reliability uses the smaller effort.
example : cost weakest 0 ![(1 / 2 : ℝ≥0), 1] = 3 / 2 := by
  norm_num [cost, weakest, clip, Aggregation.eval, Fin.univ_succ, Finset.inf'_insert]

-- The game's payoff is the negated cost: agent `1` pays `2 * (1 - P (1/2)) + 1 = 2`.
example : (game weakest).payoff 1 ![(1 / 2 : ℝ≥0), 1] = -2 := by
  norm_num [game, cost, weakest, clip, Aggregation.eval, Fin.univ_succ, Finset.inf'_insert]

-- With `P t = min (max t 0) 1`, benefit `2` and unit cost `1`, the stand-alone cost is
-- `2 - z` on `[0, 1]` and `z` beyond, so the stand-alone optimum is `1`.
example (i : Fin 2) : IsStandaloneOptimum weakest i 1 := by
  intro w
  have hw : (0 : ℝ) ≤ w := w.coe_nonneg
  simp only [weakest, clip, NNReal.coe_one, max_eq_left zero_le_one, min_self, max_eq_left hw]
  rcases le_total (w : ℝ) 1 with h | h
  · rw [min_eq_left h]
    linarith
  · rw [min_eq_right h]
    linarith

-- Effort `0` is not a stand-alone optimum there: effort `1` costs less.
example : ¬ IsStandaloneOptimum weakest 0 0 := by
  intro h
  have := h 1
  simp only [weakest, clip, NNReal.coe_zero, NNReal.coe_one] at this
  norm_num at this
