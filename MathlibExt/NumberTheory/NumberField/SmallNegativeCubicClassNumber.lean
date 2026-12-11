/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.ClassNumber

/-!
# Cubic fields of small negative discriminant

## References

* J. S. Milne, *Algebraic Number Theory*, v3.08 (July 19, 2020), Example 4.7, p. 71.
  https://www.jmilne.org/math/CourseNotes/ANT.pdf
-/

public section

namespace NumberField

open Module InfinitePlace

/-- **Class number one for small negative cubic discriminants.** A cubic number field $K$ whose
discriminant satisfies $-49\le d_K<0$ has class number one. Milne, *Algebraic Number Theory*,
Example 4.7, p. 71. -/
theorem classNumber_eq_one_of_cubic_discr (K : Type*) [Field K] [NumberField K]
    (hK : finrank ℚ K = 3) (hlo : -49 ≤ discr K) (hneg : discr K < 0) : classNumber K = 1 := by
  have hsig := card_add_two_mul_card_eq_rank K
  rw [hK] at hsig
  have h₂ : nrComplexPlaces K = 1 := by
    have hn : nrComplexPlaces K ≠ 0 := by
      intro h
      have hs := sign_discr K
      rw [Int.sign_eq_neg_one_of_neg hneg, h, pow_zero] at hs
      contradiction
    omega
  apply classNumber_eq_one_iff.mpr <| RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt ?_
  rw [hK, h₂, pow_one, abs_of_neg hneg, Int.cast_neg]
  have hbound : -(discr K : ℝ) ≤ 49 := by exact_mod_cast (by omega : -(discr K) ≤ 49)
  refine hbound.trans_lt ?_
  norm_num
  nlinarith [Real.pi_gt_d2, sq_nonneg (Real.pi - 3.14)]

end NumberField
