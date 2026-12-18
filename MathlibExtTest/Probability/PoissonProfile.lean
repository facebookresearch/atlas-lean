/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PoissonProfile
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Tests of the Poisson cutoff expression -/

open MathlibExt.Probability.PoissonProfile ProbabilityTheory
open scoped NNReal

-- At the center of the window the distance is exactly 2/e - 3/e².
example : (1 / 2 : ℝ) * ∑' k : ℕ,
    |(poissonMeasure 2).real {k} - (poissonMeasure 1).real {k}| =
    2 * Real.exp (-1) - 3 * Real.exp (-2) := by
  have h := profile_nonneg_offset 0 le_rfl
  norm_num at h
  exact h

-- The cutoff expression is strictly positive at every nonnegative finite offset:
-- after factoring out exp (-(1 + d)), use exp d ≥ 1 + d.
example (c : ℝ) (hc : 0 ≤ c) :
    0 < (1 / 2 : ℝ) * ∑' k : ℕ,
      |(poissonMeasure (Real.toNNReal (1 + Real.exp (-2 * c)))).real {k} -
        (poissonMeasure 1).real {k}| := by
  rw [profile_nonneg_offset c hc]
  let d := Real.exp (-2 * c)
  have hd : 0 < d := Real.exp_pos _
  have he : Real.exp (-1) = Real.exp d * Real.exp (-(1 + d)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  change 0 < 2 * (Real.exp d * Real.exp (-(1 + d))) - (2 + d) * Real.exp (-(1 + d))
  rw [← mul_assoc, ← sub_mul]
  exact mul_pos (by linarith [Real.add_one_le_exp d]) (Real.exp_pos _)
