/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SPerfect

/-! # Tests for doubling signed perfect numbers -/

namespace MathlibExtTest.NumberTheory.SPerfectDoubling

open MetaMathlibExt

private theorem of_negative_coefficients (n : ℤ) (negatives : Finset ℕ) (hn : 1 < n.natAbs)
    (h1 : 1 ∉ negatives) (htop : (if n.natAbs ∈ negatives then (-1 : ℤ) else 1) = -n.sign)
    (hsum : ∑ d ∈ n.natAbs.divisors, (if d ∈ negatives then (-1 : ℤ) else 1) * (d : ℤ) = 0) :
    IsSPerfect {-1, 1} n := by
  apply (isSPerfect_neg_one_one_iff_signed_divisor_sum_zero n).mpr
  refine ⟨hn, fun d => if d ∈ negatives then -1 else 1, ?_, ite_eq_right h1, htop, hsum⟩
  intro d _
  by_cases hd : d ∈ negatives
  · exact Or.inl (ite_eq_left hd)
  · exact Or.inr (ite_eq_right hd)

-- Even case: only the old divisors 4 and 12 have doubles that are new divisors.
example : IsSPerfect {-1, 1} (12 : ℤ) ∧ IsSPerfect {-1, 1} (24 : ℤ) := by
  exact ⟨of_negative_coefficients 12 {2, 12} (by decide) (by decide) (by decide) (by decide),
    of_negative_coefficients 24 {2, 4, 24} (by decide) (by decide) (by decide) (by decide)⟩

-- Odd case: each divisor of 945 acquires a new double, which takes its coefficient.
set_option maxRecDepth 8192 in
example : IsSPerfect {-1, 1} (945 : ℤ) ∧ IsSPerfect {-1, 1} (1890 : ℤ) := by
  exact ⟨of_negative_coefficients 945 {15, 945} (by decide) (by decide) (by decide) (by decide),
    of_negative_coefficients 1890 {15, 30, 945, 1890}
      (by decide) (by decide) (by decide) (by decide)⟩

-- For negative inputs the largest positive divisor has coefficient 1, not -1.
example : IsSPerfect {-1, 1} (-24 : ℤ) ∧ IsSPerfect {-1, 1} (-48 : ℤ) := by
  exact ⟨of_negative_coefficients (-24) {4, 6, 8, 12}
      (by decide) (by decide) (by decide) (by decide),
    of_negative_coefficients (-48) {4, 6, 12, 16, 24}
      (by decide) (by decide) (by decide) (by decide)⟩

example : IsSPerfect {-1, 1} (24 : ℤ) :=
  isSPerfect_neg_one_one_two_mul 12 isSPerfect_neg_one_one_twelve

end MathlibExtTest.NumberTheory.SPerfectDoubling
