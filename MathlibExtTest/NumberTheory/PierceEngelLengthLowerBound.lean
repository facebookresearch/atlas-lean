/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PierceEngelLengthLowerBound

open scoped Nat

example : 4 ≤ PierceExpansion.maxLength 121 :=
  PierceExpansion.findGreatest_factorial_sub_one_le_maxLength 121 (by decide)

example : 3 ≤ EngelExpansion.maxLength 9 :=
  EngelExpansion.log2_sub_one_le_maxLength 9 (by decide)

-- The left sides drop by one when crossing below the thresholds.
example : Nat.findGreatest (fun k => k ! < 120) 120 - 1 = 3 := by decide
example : Nat.log2 (8 - 1) = 2 := by decide
