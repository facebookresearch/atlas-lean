/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ThreeIntegersSymmetricSquaresFamily333
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace MathlibExt.NumberTheory.ThreeIntegersSymmetricSquaresWanted

-- Both vanishing and nonvanishing parameters are allowed.
example : HasSquareElementarySymmetricFunctions 0 0 0 := by
  simpa using (hasSquareElementarySymmetricFunctions_family333_and_entries_square 0 0).1

example : IsSquare (4 * 1 ^ 2 * 2 ^ 2 * (1 ^ 2 + 2 ^ 2) ^ 2 *
    (1 ^ 4 - 6 * 1 ^ 2 * 2 ^ 2 + 2 ^ 4) ^ 2 *
    (1 ^ 12 - 26 * 1 ^ 10 * 2 ^ 2 + 79 * 1 ^ 8 * 2 ^ 4 - 44 * 1 ^ 6 * 2 ^ 6 +
      79 * 1 ^ 4 * 2 ^ 8 - 26 * 1 ^ 2 * 2 ^ 10 + 2 ^ 12) ^ 2 : ℤ) :=
  (hasSquareElementarySymmetricFunctions_family333_and_entries_square 1 2).2.2.2

#print axioms hasSquareElementarySymmetricFunctions_family333_and_entries_square

end MathlibExt.NumberTheory.ThreeIntegersSymmetricSquaresWanted
