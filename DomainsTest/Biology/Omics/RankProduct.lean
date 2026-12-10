/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Omics.RankProduct

/-!
# Tests for rank product counts and their integral upper bound

* `rankProductCount 2 2 3 = 3`: of the four rank pairs in `{1, 2}^2`, all but `(2, 2)` have
  product at most `3`.
* With no replicate the count is `Θ(ρ - 1)`.
* `rankProductUpperBound n 0 1 = 1`, and the bound vanishes below `1` at every level.
-/

@[expose] public section

open Domains.Biology.Omics.RankProduct

namespace DomainsTest.Biology.Omics.RankProduct

/-- Of the four rank pairs in `{1, 2}^2`, three have product at most `3`. -/
theorem rankProductCount_two_two_three : rankProductCount 2 2 3 = 3 := by
  have h : ∀ m : ℕ, ((m : ℝ) ≤ 3 ↔ m ≤ 3) := fun m => by norm_cast
  simp only [rankProductCount, h]
  decide

/-- With no replicate, the count is `Θ(ρ - 1)`. -/
theorem rankProductCount_zero (n : ℕ) (ρ : ℝ) :
    rankProductCount n 0 ρ = if 1 ≤ ρ then 1 else 0 := by
  simp [rankProductCount]

/-- The upper bound at level `0` and `ρ = 1` is `1`. -/
theorem rankProductUpperBound_zero_one (n : ℕ) : rankProductUpperBound n 0 1 = 1 := by
  simp [rankProductUpperBound]

/-- The upper bound vanishes below `1` at every positive level. -/
theorem rankProductUpperBound_succ_half (n k : ℕ) :
    rankProductUpperBound n (k + 1) (1 / 2) = 0 := by
  norm_num [rankProductUpperBound]

end DomainsTest.Biology.Omics.RankProduct
