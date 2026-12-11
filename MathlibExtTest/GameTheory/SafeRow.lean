/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SafeRow
import MathlibExt.Analysis.Convex.StdSimplexWeights
import Mathlib.Tactic

open MathlibExt.GameTheory.SafeRow MathlibExt.GameTheory.ZeroSumOptimal
open MathlibExt.GameTheory.ZeroSumLP Convexity

-- Both column endpoints are optimal for the printed matrix, but neither pure column is optimal.
private noncomputable def lottery (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) : StdSimplex ℝ (Fin 2) :=
  StdSimplex.ofWeights ![q, 1 - q] (by intro i; fin_cases i <;> simp [hq.1, sub_nonneg.mpr hq.2])
    (by simp [Fin.sum_univ_two])

example : IsMinimaxStrategy (game 3 3 2) (lottery (1/3) (by constructor <;> norm_num)) ∧
    IsMinimaxStrategy (game 3 3 2) (lottery (2/3) (by constructor <;> norm_num)) ∧
    (∀ j : Fin 2, ¬ IsMinimaxStrategy (game 3 3 2) (.single j)) := by
  have iff (y : StdSimplex ℝ (Fin 2)) := (three_prize_solution (.single 2) y).2.2
  refine ⟨(iff _).mpr ?_, (iff _).mpr ?_, ?_⟩
  · norm_num [lottery]
  · norm_num [lottery]
  · intro j; rw [iff]; fin_cases j <;> norm_num [StdSimplex.single]

-- Asymmetric prizes 6 and 3 switch at c=2. Exactly there an optimal row can randomize
-- over all three actions, although the column law is still pinned to a single point.
private noncomputable def threeWay : StdSimplex ℝ (Fin 3) :=
  StdSimplex.ofWeights ![1/6, 1/3, 1/2] (by intro i; fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_three])

example (y : StdSimplex ℝ (Fin 2)) : IsMaximinStrategy (game 6 3 2) threeWay ∧
    (IsMinimaxStrategy (game 6 3 2) y ↔ y.weights 0 = 1 / 3) := by
  have H := optimal_lotteries 6 3 2 (by norm_num) (by norm_num) threeWay y
  constructor
  · exact H.2.1.mpr (by norm_num [threeWay])
  · rw [H.2.2]; norm_num; constructor <;> intro h
    · exact le_antisymm h.2 h.1
    · simp [h]

-- Lowering only the safe prize destroys optimality of the same all-positive lottery.
example : ¬ IsMaximinStrategy (game 6 3 1) threeWay := by
  rw [(optimal_lotteries 6 3 1 (by norm_num) (by norm_num) threeWay (.single 0)).2.1]
  norm_num [threeWay]
