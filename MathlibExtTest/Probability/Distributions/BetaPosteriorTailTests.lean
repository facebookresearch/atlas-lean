/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Distributions.BetaPosteriorTail

open ProbabilityTheory InformationTheory MeasureTheory Set

namespace MathlibExtTest.Probability.Distributions.BetaPosteriorTail

-- Zero successes is allowed; the cutoff is not rounded to a fictitious success.
example (f : ℕ) :
    let x : unitInterval := ⟨1 / 3, by constructor <;> norm_num⟩
    let y : unitInterval := ⟨2 / 3, by constructor <;> norm_num⟩
    (betaMeasure 1 ((f : ℝ) + 1)).real (Ioi (2 / 3 : ℝ)) ≤
      Real.exp (-((f + 1 : ℕ) : ℝ) * (binaryRelativeEntropy x y).toReal) := by
  dsimp only
  let x : unitInterval := ⟨1 / 3, by constructor <;> norm_num⟩
  let y : unitInterval := ⟨2 / 3, by constructor <;> norm_num⟩
  have hx : 0 < (x : ℝ) := by norm_num [x]
  have hxy : (x : ℝ) < y := by norm_num [x, y]
  have hy : (y : ℝ) < 1 := by norm_num [y]
  have hcut : ((0 : ℕ) : ℝ) ≤ ((0 + f + 1 : ℕ) : ℝ) * x := by
    simp only [Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) hx.le
  simpa [x, y] using betaMeasure_nat_real_Ioi_le_exp_binaryRelativeEntropy 0 f hx hxy hy hcut

end MathlibExtTest.Probability.Distributions.BetaPosteriorTail
