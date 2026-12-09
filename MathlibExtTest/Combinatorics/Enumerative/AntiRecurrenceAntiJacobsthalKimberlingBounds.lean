/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.AntiRecurrenceAntiJacobsthalKimberlingBounds
import Mathlib.Tactic.NormNum

/-!
# Tests of Kimberling's anti-Jacobsthal bounds

The examples exercise all three residue classes of `n - 1` modulo three and all three
pairs of inequalities in `antiJacobsthal_kimberling_bounds`.

Source: Robbert Fokkink and Gandhar Joshi, *Anti-Recurrence Sequences*, INTEGERS 26 (2026),
Article A24, Theorem 2.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.AntiRecurrenceAntiJacobsthalKimberlingBounds

open MetaMathlibExt

example : (24 ≤ (antiRecurrence [2, 1] 4 : ℤ) ∧ (antiRecurrence [2, 1] 4 : ℤ) ≤ 27) ∧
    antiRecurrenceComplement [2, 1] 7 = 8 ∧ antiRecurrenceComplement [2, 1] 8 = 9 := by
  have h := antiJacobsthal_kimberling_bounds (n := 4) (by decide)
  norm_num only [Nat.cast_ofNat] at h
  omega

example : (31 ≤ (antiRecurrence [2, 1] 5 : ℤ) ∧ (antiRecurrence [2, 1] 5 : ℤ) ≤ 34) ∧
    (10 ≤ antiRecurrenceComplement [2, 1] 9 ∧ antiRecurrenceComplement [2, 1] 9 ≤ 11) ∧
    (11 ≤ antiRecurrenceComplement [2, 1] 10 ∧ antiRecurrenceComplement [2, 1] 10 ≤ 12) := by
  have h := antiJacobsthal_kimberling_bounds (n := 5) (by decide)
  norm_num only [Nat.cast_ofNat] at h
  omega

example : (38 ≤ (antiRecurrence [2, 1] 6 : ℤ) ∧ (antiRecurrence [2, 1] 6 : ℤ) ≤ 41) ∧
    (12 ≤ antiRecurrenceComplement [2, 1] 11 ∧ antiRecurrenceComplement [2, 1] 11 ≤ 13) ∧
    antiRecurrenceComplement [2, 1] 12 = 14 := by
  have h := antiJacobsthal_kimberling_bounds (n := 6) (by decide)
  norm_num only [Nat.cast_ofNat] at h
  omega

end MathlibExtTest.Combinatorics.Enumerative.AntiRecurrenceAntiJacobsthalKimberlingBounds
