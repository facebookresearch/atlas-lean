/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Backtracking.Turnpike.Insert

/-! An equidistant insertion charges two copies, and each pair is counted only once. -/

namespace Int.Turnpike.TestsInsert
open MetaMathlibExt.Complexity.NPComplete.PartialDigestSuperset

example : incident {0,8} 4 = ({4,4} : Multiset ℕ) := by decide
example : (distances ({-3,-1,1,3} : Finset ℤ)).card = 6 := by rw [card_distances]; decide

end Int.Turnpike.TestsInsert
