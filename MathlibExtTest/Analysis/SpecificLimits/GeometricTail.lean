/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecificLimits.GeometricTail

/-! Tests for the tails of geometric series: the tail from `1` of `∑ (1/2) ^ n` is `1`, and the
tail from `0` is the whole series. -/

@[expose] public section

namespace MathlibExtTest.Analysis.SpecificLimits.GeometricTail

/-- `∑_{n ≥ 1} (1/2) ^ n = 1`. -/
example : HasSum (fun n : ℕ => if 1 ≤ n then (1 / 2 : ℝ) ^ n else 0) 1 := by
  have h := hasSum_geometric_tail_of_norm_lt_one (x := (1 / 2 : ℝ)) (by norm_num) 1
  norm_num at h ⊢
  exact h

/-- The tail from `0` is the whole geometric series: `∑_{n ≥ 0} (1/3) ^ n = 3 / 2`. -/
example : HasSum (fun n : ℕ => if 0 ≤ n then (1 / 3 : ℝ) ^ n else 0) (3 / 2) := by
  have h := hasSum_geometric_tail_of_norm_lt_one (x := (1 / 3 : ℝ)) (by norm_num) 0
  norm_num at h
  norm_num
  exact h

end MathlibExtTest.Analysis.SpecificLimits.GeometricTail
