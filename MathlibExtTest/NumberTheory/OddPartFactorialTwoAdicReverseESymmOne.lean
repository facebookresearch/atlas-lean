/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OddPartFactorialTwoAdicReverseESymmOne
import Mathlib.Tactic.NormNum

/-! # Regression tests for the first reversed symmetric sum of the dyadic odd numbers -/

namespace MetaMathlibExt

-- Independently compute the first two sums, on {1, 3} and {1, 3, 5, 7}.
example : reverseESymm 1 (integerMultiset (oddBelowTwoPow 2)) = (4 : ℤ) := by decide

example : reverseESymm 1 (integerMultiset (oddBelowTwoPow 3)) = (176 : ℤ) := by decide

example : (128 : ℤ) ∣ reverseESymm 1 (integerMultiset (oddBelowTwoPow 4)) - 64 := by
  simpa using reverseESymm_one_oddSet_congr 4 (by decide)

end MetaMathlibExt
