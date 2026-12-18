/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.TheoryOfComputation.SubwordHistory

/-!
# Tests for scalar multiples and powers of subword histories

The word `ab` has scattered count two in `aab`, represented by the distinct
Boolean letters `false` and `true`. We apply `extended_subwordHistory_eval`
to check positive, zero and negative scalars, and zero and cubic powers.

Source: S. Seki, "Absoluteness of subword inequality is undecidable",
Theoretical Computer Science 418:116–120, 2012, doi:10.1016/j.tcs.2011.10.017,
Proposition 1 of arXiv:1108.2758v1.
-/

namespace MathlibExtTest.TheoryOfComputation.SubwordHistory

open Cslib.SubwordHistoryWanted

private def ab : SubwordHistory Bool := .monomial [false, true]

private theorem eval_ab : eval ab [false, false, true] = 2 := by
  decide

example : eval (scalarMul 3 ab) [false, false, true] = 6 := by
  simpa [eval_ab] using
    (extended_subwordHistory_eval ab 3 0 [false, false, true]).1

example : eval (scalarMul 0 ab) [false, false, true] = 0 := by
  simpa [eval_ab] using
    (extended_subwordHistory_eval ab 0 0 [false, false, true]).1

example : eval (scalarMul (-3) ab) [false, false, true] = -6 := by
  simpa [eval_ab] using
    (extended_subwordHistory_eval ab (-3) 0 [false, false, true]).1

example : eval (powSH ab 0) [false, false, true] = 1 := by
  simpa [eval_ab] using
    (extended_subwordHistory_eval ab 0 0 [false, false, true]).2

example : eval (powSH ab 3) [false, false, true] = 8 := by
  simpa [eval_ab] using
    (extended_subwordHistory_eval ab 0 3 [false, false, true]).2

end MathlibExtTest.TheoryOfComputation.SubwordHistory
