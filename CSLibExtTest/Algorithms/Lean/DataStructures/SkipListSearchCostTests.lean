/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.SkipListSearchCost

/-!
# Costed skip-list search tests

Keys `1, 3, 5` with heights `2, 1, 1`. Query `4` takes two forward hops and one drop, then one
equality test against `5` and returns no value (cost `3`, then `4`). Query `6` ends with an empty
suffix and pays no equality test (cost `4`, then `4`). Query `3` finds its value.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.SkipListSearchCostTests

open SkipList

private def threeKeys : SkipList Nat String :=
  insert 5 "five" 1 <| insert 3 "three" 1 <| insert 1 "one" 2 empty

example : (searchNavigation 4 threeKeys).time = 3 := by decide
example : (searchWithEquality 4 threeKeys).ret = none := by decide
example : (searchWithEquality 4 threeKeys).time = 4 := by decide
example : (searchNavigation 6 threeKeys).time = 4 := by decide
example : (searchWithEquality 6 threeKeys).ret = none := by decide
example : (searchWithEquality 6 threeKeys).time = 4 := by decide
example : (searchWithEquality 3 threeKeys).ret = some "three" := by decide

end Cslib.Algorithms.Lean.SkipListSearchCostTests
