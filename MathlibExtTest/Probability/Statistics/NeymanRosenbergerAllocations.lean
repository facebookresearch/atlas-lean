/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.NeymanRosenbergerAllocations
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Positivity

/-! # Comparing the two optimal allocations on asymmetric binary trials -/

open Set WantedExt.Probability.NeymanRosenbergerAllocationsWanted

namespace MathlibExtTest.Probability.Statistics.NeymanRosenbergerAllocations

private noncomputable def varScale (x : ℝ) := (4 / 25) / x + (4 / 25) / (1 - x)

private noncomputable def failureScale (x : ℝ) := (x / 5 + (1 - x) * (4 / 5)) * varScale x

-- The arms have the same response variance but different failure rates. The two global
-- minimizers therefore differ; this exercises the allocation fractions, not just feasibility.
example : IsMinOn varScale (Ioo 0 1) (1 / 2) ∧ IsMinOn failureScale (Ioo 0 1) (2 / 3) := by
  have h := neyman_rosenberger_optimal_allocations (4 / 5) (1 / 5) (by constructor <;> norm_num)
    (by constructor <;> norm_num)
  have n := h.2.1.2.1
  have r := h.2.2.1.2.1
  have rt : √(4 / 5 : ℝ) = 2 * √(1 / 5 : ℝ) := by
    rw [show (4 / 5 : ℝ) = 4 * (1 / 5) by norm_num, Real.sqrt_mul (by norm_num)]
    norm_num
  have ratio : √(4 / 5 : ℝ) / (√(4 / 5 : ℝ) + √(1 / 5 : ℝ)) = 2 / 3 := by
    rw [rt]
    field_simp [ne_of_gt (by positivity : 0 < √(1 / 5 : ℝ))]
    ring
  rw [ratio] at r
  norm_num at n r
  refine ⟨n, ?_⟩
  unfold failureScale varScale
  simpa only [div_eq_mul_inv, one_mul] using r

-- Fixing V / n = 1 / 100, the ethical target needs a larger real sample size (72 vs 64),
-- yet has fewer expected failures (144 / 5 vs 32).
example : varScale (1 / 2) / (1 / 100) = 64 ∧ varScale (2 / 3) / (1 / 100) = 72 ∧
    failureScale (1 / 2) / (1 / 100) = 32 ∧ failureScale (2 / 3) / (1 / 100) = 144 / 5 := by
  norm_num [varScale, failureScale]

-- When the better arm has less variance, the Neyman allocation can give it less than
-- half. Rosenberger's direction conclusion is specific to the failure objective.
example :
    let p : ℝ := 9 / 10
    let q : ℝ := 1 / 2
    √(p * (1 - p)) / (√(p * (1 - p)) + √(q * (1 - q))) = 3 / 8 ∧
      1 / 2 < √p / (√p + √q) := by
  dsimp only
  constructor
  · norm_num [Real.sqrt_div]
  · exact (neyman_rosenberger_optimal_allocations (9 / 10) (1 / 2)
      (by constructor <;> norm_num) (by constructor <;> norm_num)).2.2.2.1.mpr (by norm_num)

end MathlibExtTest.Probability.Statistics.NeymanRosenbergerAllocations
