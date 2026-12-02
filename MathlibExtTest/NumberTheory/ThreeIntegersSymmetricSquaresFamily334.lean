/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ThreeIntegersSymmetricSquaresFamily334
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace MathlibExt.NumberTheory.ThreeIntegersSymmetricSquaresWanted

-- Equal and signed parameters are valid in the nondegenerate family.
example : HasSquareElementarySymmetricFunctions 139264 73728 156672 := by
  convert (hasSquareElementarySymmetricFunctions_family334_and_entries_sum_two_nonzero_squares
    1 1 (by decide) (by decide)).1 using 1 <;> norm_num

example : IsSumTwoNonzeroSquaresℤ 73728 := by
  convert (hasSquareElementarySymmetricFunctions_family334_and_entries_sum_two_nonzero_squares
    (-1) 1 (by decide) (by decide)).2.2.1 using 1; norm_num

#print axioms hasSquareElementarySymmetricFunctions_family334_and_entries_sum_two_nonzero_squares

end MathlibExt.NumberTheory.ThreeIntegersSymmetricSquaresWanted
