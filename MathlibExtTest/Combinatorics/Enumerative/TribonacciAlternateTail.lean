/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Enumerative.TribonacciAlternateTail

/-! # Tests for the alternate-tail Tribonacci identity -/

namespace MathlibExtTest.TribonacciAlternateTail

open MathlibExt.Combinatorics.Enumerative.NColorCompositionsWanted

-- Other initial values can satisfy the same identity. Check the sequence itself, including its
-- integer extension, independently of the formula.
example : [trib (-1), trib 0, trib 1, trib 2, trib 3, trib 4, trib 5, trib 6] =
    [0, 1, 0, 1, 2, 3, 6, 11] := by decide

-- The first admissible odd index has an empty sum. The first even index has one *zero* term.
example : (Finset.Icc 1 (3 / 2 - 1 : ℤ)) = ∅ ∧ trib 3 = trib 2 + 1 := by decide
example : (Finset.Icc 1 (4 / 2 - 1 : ℤ)) = {1} ∧ trib 1 = 0 ∧ trib 4 = trib 3 + 1 := by decide

-- Both parities have a two-term tail; its last term is zero at 6 and nonzero at 7.
example : trib 6 = trib 5 + 1 + 2 * (trib 3 + trib 1) ∧ trib 6 = 11 := by decide
example : trib 7 = trib 6 + 1 + 2 * (trib 4 + trib 2) ∧ trib 7 = 20 := by decide

-- At 9, the inclusive odd endpoint t(2) contributes twice: 68, not 66.
example : trib 9 = trib 8 + 1 + 2 * (trib 6 + trib 4 + trib 2) ∧ trib 9 = 68 := by decide

-- Neither consecutive indices nor omitting the last odd-case summand gives the identity.
example : trib 6 ≠ trib 5 + 1 + 2 * (trib 3 + trib 2) := by decide
example : trib 7 ≠ trib 6 + 1 + 2 * trib 4 := by decide

-- Extending the formula to n = 1 would assert that 0 = 2.
example : trib 1 ≠ trib 0 + 1 + 2 * ∑ i ∈ Finset.Icc 1 (1 / 2 - 1 : ℤ), trib (1 - 2 * i - 1) := by
  decide

-- Importing only the new production module gives the full theorem, not just the examples above.
example (n : ℤ) (hn : 3 ≤ n) :
    trib n = trib (n - 1) + 1 + 2 * ∑ i ∈ Finset.Icc 1 (n / 2 - 1), trib (n - 2 * i - 1) :=
  trib_eq_add_one_add_sum n hn

end MathlibExtTest.TribonacciAlternateTail
