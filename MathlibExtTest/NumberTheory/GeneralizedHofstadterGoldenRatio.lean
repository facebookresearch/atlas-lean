/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeneralizedHofstadterGoldenRatio

/-! Golden-ratio floors computed from Hofstadter's G-sequence, and the hypothesis `1 ≤ m`. -/

open scoped goldenRatio

namespace MetaMathlibExt.GeneralizedHofstadterGoldenRatioTest

private theorem hofstadterF_two_ten : hofstadterF 2 10 = 6 := by decide

-- The closed form evaluates `⌊11/φ⌋` from the recursion of `G`.
example : ⌊((10 : ℕ) + 1 : ℝ) / φ⌋₊ = 6 := by
  rw [← hofstadterF_two_eq_floor, hofstadterF_two_ten]

-- Since `G(10) = 6`, the lower Wythoff numbers up to `10` are `⌊kφ⌋` for `k ≤ 6` exactly:
-- `⌊6φ⌋ ≤ 10 < ⌊7φ⌋`.
example : ⌊((6 : ℕ) : ℝ) * φ⌋₊ ≤ 10 ∧ ¬ ⌊((7 : ℕ) : ℝ) * φ⌋₊ ≤ 10 := by
  rw [floor_mul_goldenRatio_le_iff, floor_mul_goldenRatio_le_iff, hofstadterF_two_ten]
  decide

-- For `m = 1`: `⌊φ⌋ = 1`, so `⌊φ⌋ + 1 = ⌊φ²⌋` and `⌊2φ⌋ = ⌊φ²⌋ + 1`.
example : ⌊((⌊((1 : ℕ) : ℝ) * φ⌋₊ : ℕ) : ℝ) * φ⌋₊ + 1 = ⌊((1 : ℕ) : ℝ) * φ ^ 2⌋₊ :=
  (floor_floor_mul_goldenRatio_mul_goldenRatio le_rfl).1

-- The identities need `1 ≤ m`: for `m = 0` the first one reads `0 + 1 = 0`.
example : ⌊((⌊((0 : ℕ) : ℝ) * φ⌋₊ : ℕ) : ℝ) * φ⌋₊ + 1 ≠ ⌊((0 : ℕ) : ℝ) * φ ^ 2⌋₊ := by
  simp

end MetaMathlibExt.GeneralizedHofstadterGoldenRatioTest
