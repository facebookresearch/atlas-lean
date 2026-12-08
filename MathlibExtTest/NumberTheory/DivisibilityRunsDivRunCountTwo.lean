/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import MathlibExt.NumberTheory.DivisibilityRunsDivRunCountTwo

/-!
# Tests for the exact formula for the length-two run count

At bound `0` there are no configurations, and at bound `1` the divisor sum is `S(1) = 3`
while the run count is `A_1(2) = 104`, both directly and from the closed formula.
At bound `2`, the direct count is `1264`, as in Table 2 of Smirnov's paper.
The asymptotic tests bound the error there using an enclosure for `log 2` and check that
the public theorem supplies one constant for both bounds `2` and `10`.
-/

namespace MathlibExtTest.NumberTheory.DivisibilityRunsDivRunCountTwo

open MetaMathlibExt

-- No tuple in `[-0, 0]^5` has a nonzero first component, so there is no run.
example : divRunCount 0 2 = 0 := by decide +kernel

-- The length-two run count at bound `1`, computed directly.
example : divRunCount 1 2 = 104 := by decide +kernel

-- The direct length-two count at bound `2` matches Table 2 of the paper.
example : divRunCount 2 2 = 1264 := by decide +kernel

example : (divRunCount 0 2 : ℤ) = 0 := by
  rw [(divRunCount_two 0).2]
  decide

-- The divisor sum at bound `1` is `S(1) = 3`, via the divisor-sum identity.
example : ∑ m ∈ Finset.Icc 1 1, (2 * (1 / m) + 1) = 3 := by
  rw [(MetaMathlibExt.divRunCount_two 1).1]
  decide

-- The closed formula evaluates to the same count at bound `1`.
example : (MetaMathlibExt.divRunCount 1 2 : ℤ) = 104 := by
  rw [(MetaMathlibExt.divRunCount_two 1).2]
  decide

-- At bound 2 the unsigned multiples counts are 5 and 3, so the signed count is 1264.
example : |(divRunCount 2 2 : ℝ) - 32 * 2 ^ 3 * Real.log 2 ^ 2| ≤
    210 * 2 ^ 3 * Real.log 2 := by
  have hcount : (divRunCount 2 2 : ℤ) = 1264 := by
    rw [(divRunCount_two 2).2]
    decide
  have hc : (divRunCount 2 2 : ℝ) = 1264 := by exact_mod_cast hcount
  have hlo : (69 / 100 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hhi : Real.log 2 ≤ (7 / 10 : ℝ) := by linarith only [Real.log_two_lt_d9]
  rw [hc, abs_le]
  constructor
  · nlinarith only [hlo, hhi, mul_nonneg (sub_nonneg.mpr hhi)
      (show 0 ≤ 7 / 10 + Real.log 2 by linarith)]
  · nlinarith only [hlo, mul_nonneg (sub_nonneg.mpr hlo)
      (show 0 ≤ 69 / 100 + Real.log 2 by linarith)]

example : ∃ K : ℝ,
    (|(divRunCount 2 2 : ℝ) - 32 * 2 ^ 3 * Real.log 2 ^ 2| ≤ K * 2 ^ 3 * Real.log 2) ∧
    (|(divRunCount 10 2 : ℝ) - 32 * 10 ^ 3 * Real.log 10 ^ 2| ≤ K * 10 ^ 3 * Real.log 10) := by
  obtain ⟨K, hK⟩ := divRunCount_two_asymptotic
  exact ⟨K, hK 2 (by decide), hK 10 (by decide)⟩

end MathlibExtTest.NumberTheory.DivisibilityRunsDivRunCountTwo
