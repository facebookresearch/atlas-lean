/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.FlattenedStirlingCount

namespace MetaMathlibExt

-- The empty positive ground set contributes one, not zero.
example : flattenedStirlingCount 1 = 1 := by
  rw [flattenedStirlingCount_succ_eq_sum 0]
  decide

-- At order three the contributions from zero-block sizes 0, 1, 2 are 3, 2, 1.
example : flattenedStirlingCount 3 = 6 := by
  rw [flattenedStirlingCount_succ_eq_sum 2]
  decide

example : flattenedStirlingCount 5 = 116 := by
  rw [flattenedStirlingCount_succ_eq_sum 4]
  decide

end MetaMathlibExt
