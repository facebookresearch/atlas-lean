/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.MetricSpace.SharpLipschitzBounds

open Real Set

-- Both the constant monomial and a nonconstant one realize the endpoint of the criterion.
example : LipschitzOnWith 0 (fun x : ℝ => x ^ 0) (Icc 0 1) :=
  (lipschitzOnWith_pow_Icc_zero_one_iff 0 0).mpr (by simp)

example : LipschitzOnWith 3 (fun x : ℝ => x ^ 3) (Icc 0 1) :=
  (lipschitzOnWith_pow_Icc_zero_one_iff 3 3).mpr (by norm_num)

example : ¬ LipschitzOnWith 2 (fun x : ℝ => x ^ 3) (Icc 0 1) := by
  rw [lipschitzOnWith_pow_Icc_zero_one_iff]
  norm_num

example {f : ℝ → ℝ} (h : LipschitzOnWith 2 f (Icc 0 1)) (h0 : f 0 = 0) (h1 : f 1 = 0) :
    |f (1 / 3)| ≤ 1 := by
  simpa using abs_le_half_of_lipschitzOnWith_zero_endpoints h h0 h1
    (show (1 / 3 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)

example : ∃ f : ℝ → ℝ, LipschitzOnWith 2 f (Icc 0 1) ∧ f 0 = 0 ∧ f 1 = 0 ∧ f (1 / 2) = 1 := by
  simpa using exists_lipschitzOnWith_zero_endpoints_attaining_half 2
