/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.AscendingNaplesRecurrence

/-! # The recurrence for ascending k-Naples parking functions on small cases -/

open MetaMathlibExt

-- The second recurrence at n = 3 and k = 1: U_{3,1} = U_{3,0} + C_1 (U_{0,0} U_{2,1} +
-- U_{1,0} U_{1,1} + U_{2,0} U_{0,1}) = 5 + (0 + 1 + 0) = 6.
example : ascendingNaplesOneCount 3 1 = 6 := by
  rw [(ascendingNaplesCount_recurrence (n := 3) (k := 1) le_rfl (by norm_num)).2, catalan_one,
    one_mul]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  decide

-- The first recurrence at n = 3 and k = 2: I_{3,2} = I_{3,1} + C_2 (I_{0,1} U_{1,2} +
-- I_{1,1} U_{0,2}) = 8 + 2 (1 + 0) = 10.
example : ascendingNaplesCount 3 2 = 10 := by
  rw [(ascendingNaplesCount_recurrence (n := 3) (k := 2) (by norm_num) le_rfl).1, catalan_two]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub]
  decide
