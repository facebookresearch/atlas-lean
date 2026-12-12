/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.DistylousExtinction
import Mathlib.Tactic.NormNum

/-!
# Tests for the distylous extinction recursion

Hand-computed values at `r = 2`, `d = 1`, so `q = d / r = 1 / 2`.
-/

open Domains.Biology.PopulationDynamics.DistylousExtinction

-- At the balanced state `(1, 1)` both deaths have probability `1/6` and each birth `1/3`.
example : deathWeightA 2 1 1 1 = 1 / 6 ∧ deathWeightB 2 1 1 1 = 1 / 6 ∧
    birthWeight 2 1 = 1 / 3 := by
  unfold deathWeightA deathWeightB birthWeight; norm_num

-- At the unbalanced state `(3, 1)` the death weights follow the counts: `3/12` and `1/12`, so a
-- swap of the roles of `i` and `j` is detected.
example : deathWeightA 2 1 3 1 = 1 / 4 ∧ deathWeightB 2 1 3 1 = 1 / 12 := by
  unfold deathWeightA deathWeightB; norm_num

example : deathWeightA 2 1 3 1 + deathWeightB 2 1 3 1 + birthWeight 2 1 + birthWeight 2 1 = 1 :=
  weights_sum (by norm_num) (by norm_num) (by norm_num)

-- The total-size function `(1/2)^(i+j)` satisfies the recursion at `(1, 1)`, computed directly
-- from the weights: `1/6 · 1/2 + 1/6 · 1/2 + 1/3 · 1/8 + 1/3 · 1/8 = 1/4 = (1/2)^2`.
example : ((1 : ℝ) / 2) ^ 2 =
    deathWeightA 2 1 1 1 * (1 / 2) ^ 1 + deathWeightB 2 1 1 1 * (1 / 2) ^ 1
      + birthWeight 2 1 * (1 / 2) ^ 3 + birthWeight 2 1 * (1 / 2) ^ 3 := by
  unfold deathWeightA deathWeightB birthWeight; norm_num

-- The same instance through the theorem, with `d / r = 1 / 2`.
example : ((1 : ℝ) / 2) ^ (0 + 1 + (0 + 1)) =
    deathWeightA 2 1 (0 + 1) (0 + 1) * (1 / 2) ^ (0 + (0 + 1))
      + deathWeightB 2 1 (0 + 1) (0 + 1) * (1 / 2) ^ (0 + 1 + 0)
      + birthWeight 2 1 * (1 / 2) ^ (0 + 1 + (0 + 1 + 1))
      + birthWeight 2 1 * (1 / 2) ^ (0 + 1 + 1 + (0 + 1)) := by
  have := total_size_isRecursion (r := 2) (d := 1) (by norm_num) (by norm_num) 0 0
  norm_num at this ⊢
  linarith

-- The coupling upper bound at `q = 1/2` for `(i, j) = (1, 2)` is `1/2 + 1/4 − 1/8 = 5/8`, above the
-- lower bound `1/8` and below `1`.
example : upperBound (1 / 2) 1 2 = 5 / 8 := by unfold upperBound; norm_num

example : ((1 : ℝ) / 2) ^ (1 + 2) ≤ upperBound (1 / 2) 1 2 :=
  lower_le_upper (by norm_num) (by norm_num) 1 2

example : upperBound (1 / 2) 1 2 ≤ 1 := upper_le_one (by norm_num) (by norm_num) 1 2

-- The upper bound is `1` on the boundary.
example : upperBound (1 / 2) 0 5 = 1 ∧ upperBound (1 / 2) 4 0 = 1 :=
  ⟨upper_boundary_left _ _, upper_boundary_bottom _ _⟩

-- The coupling upper bound is a bound, not a solution of the recursion. At state `(1, 2)` with
-- `r = 2`, `d = 1`, `q = 1/2` its value is `5/8`, but the right-hand side of the recursion is
-- `(1/9)·1 + (2/9)·(3/4) + (1/3)·(9/16 + 7/16) = 11/18`; the gap is `1/72`. (At `(1, 1)` the two
-- sides happen to agree, so that state would not distinguish them.)
example : ¬ IsExtinctionSolution 2 1 (upperBound (1 / 2)) := by
  rintro ⟨_, _, h⟩
  have := h 1 2 (by norm_num) (by norm_num)
  unfold deathWeightA deathWeightB birthWeight upperBound at this
  norm_num at this
