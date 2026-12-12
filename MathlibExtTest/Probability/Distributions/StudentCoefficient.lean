/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.StudentCoefficient

/-! # Student coefficient reference tests at valid and excluded scales -/

public section

open ProbabilityTheory

namespace MathlibExtTest.Probability.Distributions.StudentCoefficient
/-- A mixed-fit test need not round the denominator degrees of freedom to an integer. -/
theorem zeroEstimate_fractionalDF :
    (studentTwoSidedPValue 0 3 (7/2) (by norm_num) (by norm_num) : ℝ) = 1 :=
  studentTwoSidedPValue_zero _ _ _ _

-- No zero or negative scale satisfies the hypothesis of the real-df reference tail.
example (s : ℝ) (hs : s ≤ 0) : ¬ ∃ h : 0 < s, (studentTwoSidedPValue 1 s 1 h one_pos : ℝ) ≤ 1 :=
  fun ⟨h, _⟩ => (not_lt_of_ge hs) h

example (d : ℝ) (hd : d ≤ 0) : ¬ ∃ h : 0 < d, (studentTwoSidedPValue 1 1 d one_pos h : ℝ) ≤ 1 :=
  fun ⟨h, _⟩ => (not_lt_of_ge hd) h

example : (studentTwoSidedPValue 1 1 1 one_pos one_pos : ℝ) = 1 / 2 := studentTwoSidedPValue_unit

example : (studentTwoSidedPValue 3 2 (4 : ℕ) (by norm_num) (by norm_num) : ℝ) =
    (studentTMeasure 4).real {t | |(3 : ℝ) / 2| ≤ |t|} :=
  studentTwoSidedPValue_nat 3 2 (by norm_num) (by decide)

end MathlibExtTest.Probability.Distributions.StudentCoefficient
