/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FareyStaircaseFloorGapsInterIicFinite
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for finiteness of small Farey staircase floor gaps

The floor gaps at most `1/4` form a finite set. The examples exhibit the distinct nonzero
values `1/6` and `13/60` in this set, including a negative input, and a zero gap at order seven.

Statements from David Harry Richman, *Lower Rational Approximations and Farey Staircases*,
INTEGERS 24 (2024), Article A37 (primary text: arXiv:2303.02935).
-/

namespace MathlibExtTest.NumberTheory.FareyStaircaseFloorGapsInterIicFinite

example : ({y : ℝ | ∃ n : ℕ, 1 ≤ n ∧ ∃ x : ℝ,
    y = ⌊(n : ℝ) * x⌋ - n * MetaMathlibExt.fareyStaircase n x} ∩ Set.Iic (1 / 4)).Finite := by
  have hε : 0 < (3 / 4 : ℝ) - Real.log 2 := by linarith [Real.log_two_lt_d9]
  have hcut : 1 - Real.log 2 - ((3 / 4 : ℝ) - Real.log 2) = 1 / 4 := by ring
  simpa only [hcut] using MetaMathlibExt.floor_gaps_inter_Iic_finite hε

example : (1 / 6 : ℝ) ∈ ({y : ℝ | ∃ n : ℕ, 1 ≤ n ∧ ∃ x : ℝ,
    y = ⌊(n : ℝ) * x⌋ - n * MetaMathlibExt.fareyStaircase n x} ∩ Set.Iic (1 / 4)) := by
  refine ⟨⟨3, by norm_num, 1 / 2, ?_⟩, by norm_num⟩
  norm_num [MetaMathlibExt.fareyStaircase, Finset.sum_Icc_succ_top]

example : (13 / 60 : ℝ) ∈ ({y : ℝ | ∃ n : ℕ, 1 ≤ n ∧ ∃ x : ℝ,
    y = ⌊(n : ℝ) * x⌋ - n * MetaMathlibExt.fareyStaircase n x} ∩ Set.Iic (1 / 4)) := by
  refine ⟨⟨5, by norm_num, -2 / 3, ?_⟩, by norm_num⟩
  norm_num [MetaMathlibExt.fareyStaircase, Finset.sum_Icc_succ_top]

example : (0 : ℝ) ∈ ({y : ℝ | ∃ n : ℕ, 1 ≤ n ∧ ∃ x : ℝ,
    y = ⌊(n : ℝ) * x⌋ - n * MetaMathlibExt.fareyStaircase n x} ∩ Set.Iic (1 / 4)) := by
  refine ⟨⟨7, by norm_num, 1 / 8, ?_⟩, by norm_num⟩
  norm_num [MetaMathlibExt.fareyStaircase, Finset.sum_Icc_succ_top]

end MathlibExtTest.NumberTheory.FareyStaircaseFloorGapsInterIicFinite
