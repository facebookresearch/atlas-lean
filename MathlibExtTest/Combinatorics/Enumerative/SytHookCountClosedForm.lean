/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.Enumerative.SytHookCountClosedForm

namespace MetaMathlibExt

private def hookFormulaAt (n k : ℕ) : ℚ :=
  (-1 : ℚ) ^ (n + k) +
    ∑ i ∈ Finset.range ((n - k - 1) / 2 + 1),
      ∑ j ∈ Finset.range (n - k - 1 - 2 * i + 1),
        (if j % 2 = (n + k - 1) % 2 then (1 : ℚ) else 0) *
          ((2 * k + 2 : ℕ) : ℚ) / ((n + k + 1 - 2 * i - j : ℕ) : ℚ) *
          (Nat.choose (n - 2 * i - 2) j : ℚ) *
          (Nat.choose (n - 2 * i - j - 1) ((n + k - j - 1) / 2 - i) : ℚ)

-- Chen's Table 2, including the smallest allowed order and the clipped binomial index.
example : hookFormulaAt 2 0 = 1 := by
  norm_num [hookFormulaAt, Finset.sum_range_succ, Nat.choose]
example : hookFormulaAt 3 0 = 1 := by
  norm_num [hookFormulaAt, Finset.sum_range_succ, Nat.choose]
private theorem hookFormula_three_one : hookFormulaAt 3 1 = 2 := by
  norm_num [hookFormulaAt, Finset.sum_range_succ, Nat.choose]
example : hookFormulaAt 4 1 = 3 := by
  norm_num [hookFormulaAt, Finset.sum_range_succ, Nat.choose]
example : hookFormulaAt 5 0 = 6 := by
  norm_num [hookFormulaAt, Finset.sum_range_succ, Nat.choose]

-- The relocated public theorem still specializes at the boundary n = k + 2.
example : (sytHookCount 3 1 : ℚ) = 2 :=
  (sytHookCount_closedForm 3 1 (by decide)).trans hookFormula_three_one

end MetaMathlibExt
