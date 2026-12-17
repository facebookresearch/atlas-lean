/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.WythoffGapPrefix

/-! # Where the final three can and cannot be kept -/

namespace MetaMathlibExt.WythoffGapPrefixTest

-- A nonempty centre: both words in the third pair are 353, not just words with prefix 35.
example : upperWythoffUnsumWord 5 = [3, 5, 3] := by
  have old : upperWythoffUnsumWord 4 = (3 :: [5]) ++ [3] :=
    upperWythoffUnsumWord_eq_of_lt_five (by decide)
  have sameSum : (upperWythoffUnsumWord 5).sum = (upperWythoffUnsumWord 4).sum := by
    have h₄ := upperWythoffUnsumWord_sum_add_two 4
    have h₅ := upperWythoffUnsumWord_sum_add_two 5
    change _ + 2 = Nat.fib 7 at h₄ h₅
    omega
  exact ((upperWythoffUnsumWord_prefix_next old).2 sameSum).trans old

-- At the preceding transition, 33 is followed by 353. Keeping the last 3 would be false.
example : [3] <+: upperWythoffUnsumWord 4 ∧ ¬ [3, 3] <+: upperWythoffUnsumWord 4 := by
  have old : upperWythoffUnsumWord 3 = (3 :: []) ++ [3] :=
    upperWythoffUnsumWord_eq_of_lt_five (by decide)
  refine ⟨(upperWythoffUnsumWord_prefix_next old).1, ?_⟩
  rw [upperWythoffUnsumWord_eq_of_lt_five (by decide : 4 < 5)]
  decide

end MetaMathlibExt.WythoffGapPrefixTest
