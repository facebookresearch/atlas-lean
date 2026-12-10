/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.ReedMullerDimensionEstimates
import Mathlib.Tactic

open MathlibExt.Combinatorics.Coding

namespace MathlibExtTest.Combinatorics.Coding.ReedMullerDimensionEstimates

-- In a 5-by-5 box the order-three slice is below the middle. Here the power bound
-- gives 8 ≤ K ≤ 10, while the Boolean-support bound alone gives nothing (3 > 2).
example : 8 ≤ boundedExponentCount 5 2 3 ∧ boundedExponentCount 5 2 3 ≤ 10 := by
  obtain ⟨hu, -, hl⟩ := boundedExponentCount_estimates (q := 5) (m := 2) (by decide) (by decide) 3
  have h := (hl (by decide)).2
  change 16 ≤ 2 * boundedExponentCount 5 2 3 at h
  exact ⟨by omega, hu⟩

-- In the same box, order six is above the middle. Complementary stars and bars
-- gives 25−6=19, strictly sharper than the half-box lower bound. The actual count is 22.
example : 19 ≤ boundedExponentCount 5 2 6 ∧ boundedExponentCount 5 2 6 = 22 := by
  have h := ((boundedExponentCount_estimates (q := 5) (m := 2) (by decide) (by decide) 6).2.1
    (by decide)).2
  exact ⟨h, by decide +kernel⟩

-- In the binary box with six variables and order one, the support bound is the
-- informative lower bound: the other low-degree term has floor-base one.
example : 6 ≤ boundedExponentCount 2 6 1 ∧ boundedExponentCount 2 6 1 = 7 := by
  have h := ((boundedExponentCount_estimates (q := 2) (m := 6) (by decide) (by decide) 1).2.2
    (by decide)).1
  exact ⟨h, by decide +kernel⟩

-- In the upper half of a box the comparison works with half-integer lower
-- estimates directly by doubling; no floor of a half-volume is taken first.
example {q m r : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) (hr : m * (q - 1) ≤ 2 * r) :
    let U := fun t ↦ min (q ^ m) ((m + t).choose t)
    let B := max (q ^ m) (2 * (q ^ m - U (m * (q - 1) - r)))
    B ≤ 2 * boundedExponentCount q m r ∧ U r ≤ B ^ 3 := by
  obtain ⟨h, _, h'⟩ := boundedExponentBounds_polynomial hq hm r
  simpa only [ite_eq_left hr] using And.intro h h'

end MathlibExtTest.Combinatorics.Coding.ReedMullerDimensionEstimates
