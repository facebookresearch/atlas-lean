/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.UpperWythoffUnsumDigitSums
import all MathlibExt.Combinatorics.Enumerative.UpperWythoffUnsumPalindrome

/-! # Gap-word digit sums at small and paired indices -/

namespace MetaMathlibExt

example : upperWythoffUnsumWord 4 = [3, 5, 3] := by
  exact (upperWythoffUnsumPalindrome_tendsto.word_eq_block
    (n := 1) (j := 4) (by decide)).trans (by rfl)

example : (upperWythoffUnsumWord 12).sum = 87 ∧ (upperWythoffUnsumWord 13).sum = 87 := by
  have he := upperWythoffUnsumWord_sum_add_two 12
  have ho := upperWythoffUnsumWord_sum_add_two 13
  change (upperWythoffUnsumWord 12).sum + 2 = 89 at he
  change (upperWythoffUnsumWord 13).sum + 2 = 89 at ho
  constructor <;> omega

end MetaMathlibExt
