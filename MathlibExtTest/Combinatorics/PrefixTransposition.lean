/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PrefixTransposition
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open PrefixTransposition

-- All three legal cuts on the reverse triple, including both cuts ending at the last entry.
example : neighbors ([2, 1, 0] : List ℕ) = [[1, 2, 0], [1, 0, 2], [0, 2, 1]] := by decide

-- An interior adjacent swap is not a prefix move on distinct entries.
example : [0, 2, 1, 3] ∉ neighbors ([0, 1, 2, 3] : List ℕ) := by decide

-- A fixed suffix is allowed, as is exchanging a prefix with the entire remaining block.
example : [2, 3, 0, 1, 4] ∈ neighbors ([0, 1, 2, 3, 4] : List (Fin 5)) := by decide
example : [2, 3, 0, 1] ∈ neighbors ([0, 1, 2, 3] : List (Fin 4)) := by decide

example : neighbors ([] : List ℕ) = [] ∧ neighbors [0] = [] := by decide
example : diameter 1 = 0 := Nat.eq_zero_of_le_zero (diameter_le 1)

-- Exhibit two actual moves, and independently rule out a one-move solution.
example : Within 2 ([2, 1, 0] : List ℕ) [0, 1, 2] :=
  ⟨[1, 2, 0], by decide, [0, 1, 2], by decide, rfl⟩

example : ¬ Within 1 ([2, 1, 0] : List ℕ) [0, 1, 2] := by
  rintro ⟨r, hr, he⟩
  change r = [0, 1, 2] at he
  subst r
  exact (by decide : [0, 1, 2] ∉ ([2, 1, 0] : List ℕ) :: neighbors [2, 1, 0]) hr

-- The exact diameters rule out the proposed real-logarithm upper bound at 3 and 4.
private theorem log_gap {n : ℕ} (hn : 3 ≤ n) (hn' : n ≤ 7) :
    (n : ℝ) - Real.logb 2 n < (diameter n : ℝ) := by
  rw [diameter_eq_of_two_le_of_le_seven (by omega : 2 ≤ n) hn', Nat.cast_sub (by omega : 1 ≤ n),
    Nat.cast_one]
  have h : (1 : ℝ) < Real.logb 2 (n : ℝ) := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by exact_mod_cast (by omega : 0 < n)),
      Real.rpow_one]
    exact_mod_cast (by omega : 2 < n)
  linarith

example : (3 : ℝ) - Real.logb 2 3 < (diameter 3 : ℝ) := log_gap (n := 3) (by decide) (by decide)
example : (4 : ℝ) - Real.logb 2 4 < (diameter 4 : ℝ) := log_gap (n := 4) (by decide) (by decide)
