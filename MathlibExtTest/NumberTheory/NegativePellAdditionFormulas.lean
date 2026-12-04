/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.NegativePellAdditionFormulas

/-! # Tests for the negative Pell addition and doubling formulas -/

namespace MathlibExtTest.NumberTheory.NegativePellAdditionFormulas

open MetaMathlibExt

-- Compute both coordinates by the recurrence, then check all six identities at `m = 3, n = 1`.
example :
    negPellF 2 4 = negPellF 2 3 * negPellF 2 1 + 2 * negPellG 2 3 * negPellG 2 1 ∧
      negPellG 2 4 = negPellF 2 3 * negPellG 2 1 + negPellG 2 3 * negPellF 2 1 ∧
      negPellF 2 2 =
        (-1) ^ (1 : ℕ) * (negPellF 2 3 * negPellF 2 1 - 2 * negPellG 2 3 * negPellG 2 1) ∧
      negPellG 2 2 =
        (-1) ^ (2 : ℕ) * (negPellF 2 3 * negPellG 2 1 - negPellG 2 3 * negPellF 2 1) ∧
      negPellF 2 2 = negPellF 2 1 ^ 2 + 2 * negPellG 2 1 ^ 2 ∧
      negPellG 2 2 = 2 * negPellF 2 1 * negPellG 2 1 := by
  have h₂ := negPell_succ 2 1
  norm_num [negPellFund_two, negPellF_two_one] at h₂
  have h₃ := negPell_succ 2 2
  norm_num [negPellFund_two, h₂] at h₃
  have h₄ := negPell_succ 2 3
  norm_num [negPellFund_two, h₃] at h₄
  norm_num [negPellF_two_one, h₂, h₃, h₄]

-- The public theorem also applies at `d = 1` and equal indices.
example : negPellG 1 (1 - 1) =
    (-1) ^ (1 + 1 : ℕ) * (negPellF 1 1 * negPellG 1 1 - negPellG 1 1 * negPellF 1 1) :=
  (negPell_addition_formulas 1 ⟨0, 1, by decide⟩ 1 1 (by decide)).2.2.2.1

end MathlibExtTest.NumberTheory.NegativePellAdditionFormulas
