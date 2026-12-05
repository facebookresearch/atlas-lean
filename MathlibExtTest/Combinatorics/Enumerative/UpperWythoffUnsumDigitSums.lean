/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.UpperWythoffUnsumDigitSums

/-! # Gap-word digit sums at small and paired indices -/

namespace MetaMathlibExt

example : upperWythoffUnsumWord 4 = [3, 5, 3] :=
  upperWythoffUnsumWord_eq_of_lt_five (by decide)

-- The first three words are 3, 3, 33; the preceding marker contributes 2 to each sum.
example : (upperWythoffUnsumWord 0).sum + 2 = Nat.fib 5 ∧
    (upperWythoffUnsumWord 1).sum + 2 = Nat.fib 5 ∧
    (upperWythoffUnsumWord 2).sum + 2 = Nat.fib 6 := by
  rw [upperWythoffUnsumWord_eq_of_lt_five (j := 0) (by decide),
    upperWythoffUnsumWord_eq_of_lt_five (j := 1) (by decide),
    upperWythoffUnsumWord_eq_of_lt_five (j := 2) (by decide)]
  decide

example : ∃ m, (upperWythoffUnsumWord 2).sum + 2 = Nat.fib m :=
  upperWythoffUnsumWord_sum_add_two_isFib 2

example : (upperWythoffUnsumWord 12).sum = 87 ∧ (upperWythoffUnsumWord 13).sum = 87 := by
  have he := upperWythoffUnsumWord_sum_add_two 12
  have ho := upperWythoffUnsumWord_sum_add_two 13
  change (upperWythoffUnsumWord 12).sum + 2 = 89 at he
  change (upperWythoffUnsumWord 13).sum + 2 = 89 at ho
  constructor <;> omega

end MetaMathlibExt
