/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.KArndtRecurrence

open MetaMathlibExt

-- At weight three the negative-shift correction counts the empty composition for shift -1.
example : (kArndtTotalCount (-1) 3 : ℤ) = 3 := by
  calc
    (kArndtTotalCount (-1) 3 : ℤ) = kArndtTotalCount (-1) 2 + 2 * kArndtTotalCount (-1) 1 - 1 :=
      kArndtTotalCount_recurrence.1 1 3 (by decide)
    _ = 3 := by decide

-- At the same weight the correction for shift -2 is already outside the range.
example : (kArndtTotalCount (-2) 3 : ℤ) = 4 := by
  calc
    (kArndtTotalCount (-2) 3 : ℤ) = kArndtTotalCount (-2) 2 + 2 * kArndtTotalCount (-2) 1 - 0 :=
      kArndtTotalCount_recurrence.1 2 3 (by decide)
    _ = 4 := by decide

-- For shift one the pair (3,1) first contributes at weight four.
example : (kArndtTotalCount 1 3 : ℤ) = 1 ∧ (kArndtTotalCount 1 4 : ℤ) = 2 := by
  constructor
  · exact (kArndtTotalCount_recurrence.2 1 3 (by decide)).trans (by decide)
  · exact (kArndtTotalCount_recurrence.2 1 4 (by decide)).trans (by decide)

-- Admissible first pairs: (2,1) at shift zero, (1,1) at shift -1, (5,1) at shift three, and
-- both (2,1) and (1,2) at shift -2; at shift zero no pair has weight two.
example : kArndtPairCount 0 3 = 1 ∧ kArndtPairCount 0 2 = 0 ∧ kArndtPairCount (-1) 2 = 1 ∧
    kArndtPairCount 3 6 = 1 ∧ kArndtPairCount 3 5 = 0 ∧ kArndtPairCount (-2) 3 = 2 := by
  decide

-- The first-pair convolution computes the two-part count at weight three and shift zero.
example : kArndtCompositionCount 0 3 2 = 1 := by
  rw [kArndtCompositionCount_add_two]
  decide

-- A composition has no more parts than its weight.
example (k : ℤ) (n : ℕ) : kArndtCompositionCount k n (n + 1) = 0 :=
  kArndtCompositionCount_eq_zero_of_lt k (Nat.lt_succ_self n)

example : kArndtCompositionCount (-5) 2 3 = 0 :=
  kArndtCompositionCount_eq_zero_of_lt (-5) (by decide)

-- The coefficients of the pair series are the pair counts.
example : PowerSeries.coeff 3 (kArndtPairSeries 0) = 1 := by
  rw [kArndtPairSeries, PowerSeries.coeff_mk]
  decide

-- The pair-series identity for a nonnegative and for a negative shift.
example :
    kArndtPairSeries 2 * ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2)) = PowerSeries.X ^ 5 := by
  rw [kArndtPairSeries_mul, ite_eq_left (by decide)]
  rfl

example :
    kArndtPairSeries (-3) * ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2)) =
      PowerSeries.X ^ 2 + PowerSeries.X ^ 3 - PowerSeries.X ^ 5 :=
  kArndtPairSeries_neg_mul 3
