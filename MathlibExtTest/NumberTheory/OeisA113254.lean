/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OeisA113254

/-!
# Tests for OEIS A113254

Exercises squarehood at odd indices beyond the initial values.

Source: OEIS A113254, https://oeis.org/A113254; formal proof linked from
formal-conjectures OEIS/113254.lean; see also arXiv:2605.22763,
https://github.com/mo271/formal-conjectures/blob/a32396489dcb8f86c3549b93aa358ac6a10a3a1f/FormalConjectures/OEIS/113254.wip.lean#L130.
-/

namespace MathlibExtTest.NumberTheory.OeisA113254

open MathlibExt.NumberTheory.OeisA113254Wanted

example : IsSquare (a 5) :=
  a_odd_is_square_holds 2

example : IsSquare (a 7) :=
  a_odd_is_square_holds 3

end MathlibExtTest.NumberTheory.OeisA113254
