/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinRecurrence
import Mathlib.Tactic.NormNum

/-! # Tests for the generalized Motzkin recurrence -/

namespace MetaMathlibExt

-- At a = b = 1, Laurent expansion gives M₂ = 3 - 1, M₃ = 7 - 3, and M₄ = 19 - 10.
-- Thus the two sides at index four are 6 * 9 and 9 * 4 + 9 * 2, both 54.
example : (6 : ℤ) * generalizedMotzkin 1 1 4 =
    9 * generalizedMotzkin 1 1 3 + 9 * generalizedMotzkin 1 1 2 := by
  have h₂ : generalizedMotzkin 1 1 2 = 2 :=
    congrArg (fun values : List ℤ => values[2]!) generalizedMotzkin_one_one_values
  have h₃ : generalizedMotzkin 1 1 3 = 4 :=
    congrArg (fun values : List ℤ => values[3]!) generalizedMotzkin_one_one_values
  have h₄ : generalizedMotzkin 1 1 4 = 9 :=
    congrArg (fun values : List ℤ => values[4]!) generalizedMotzkin_one_one_values
  rw [h₂, h₃, h₄]
  norm_num

-- At the first permitted index, a = 0 and b = -2 give M₀ = 1, M₁ = -2, M₂ = 4:
-- only level steps contribute. The existing computation over `ZMod 0` gives these integer values.
example : (4 : ℤ) * generalizedMotzkin 0 (-2) 2 =
    (-10) * generalizedMotzkin 0 (-2) 1 - 4 * generalizedMotzkin 0 (-2) 0 := by
  have h (k : ℕ) : generalizedMotzkin 0 (-2) k = (-2) ^ k := by
    exact cast_motzkin_of_cast_a_eq_zero 0 (-2) 0 k (by simp)
  simp only [h]
  norm_num

-- Client: both integer weights may be negative even at the first permitted index.
example : (4 : ℤ) * generalizedMotzkin (-2) (-3) 2 =
    (-15) * generalizedMotzkin (-2) (-3) 1 - (-7) * generalizedMotzkin (-2) (-3) 0 := by
  simpa using generalizedMotzkin_recurrence (-2) (-3) 0

end MetaMathlibExt
