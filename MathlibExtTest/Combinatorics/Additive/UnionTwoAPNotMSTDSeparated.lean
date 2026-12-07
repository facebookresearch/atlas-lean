/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.UnionTwoAPNotMSTD
import Mathlib.Tactic.NormNum

namespace MetaMathlibExt

-- Integral offset with overlapping difference blocks and a non-unit common step.
example : ¬ IsMSTDSet (realAPSet (-3) 4 2 ∪ realAPSet 7 1 2) :=
  not_isMSTDSet_union_two_ap (-3) 7 2 2 4 1 (by norm_num) (by norm_num) (by norm_num)

-- Aligned mixed and central blocks that are adjacent, with no missing integer difference.
example : ¬ IsMSTDSet (realAPSet 0 2 1 ∪ realAPSet 5 1 1) :=
  not_isMSTDSet_union_two_ap 0 5 1 1 2 1 (by norm_num) (by norm_num) (by norm_num)

-- Integral offset beyond the reach of the central difference block.
example : ¬ IsMSTDSet (realAPSet 0 1 1 ∪ realAPSet 20 3 1) :=
  not_isMSTDSet_union_two_ap 0 20 1 1 1 3 (by norm_num) (by norm_num) (by norm_num)

-- Nonintegral offsets, including the case in which twice the offset is integral.
example : ¬ IsMSTDSet (realAPSet 0 2 1 ∪ realAPSet (7 / 3) 4 1) :=
  not_isMSTDSet_union_two_ap 0 (7 / 3) 1 1 2 4 (by norm_num) (by norm_num) (by norm_num)

example : ¬ IsMSTDSet (realAPSet 0 2 1 ∪ realAPSet (5 / 2) 4 1) :=
  not_isMSTDSet_union_two_ap 0 (5 / 2) 1 1 2 4 (by norm_num) (by norm_num) (by norm_num)

-- Unequal steps in both orders, with a nonzero start and a fractional step.
example : ¬ IsMSTDSet (realAPSet (-6) 3 (1 / 2) ∪ realAPSet (-4) 2 3) :=
  not_isMSTDSet_union_two_ap (-6) (-4) (1 / 2) 3 3 2
    (by norm_num) (by norm_num) (by norm_num)

example : ¬ IsMSTDSet (realAPSet (-6) 2 3 ∪ realAPSet (1 / 2) 3 (1 / 2)) :=
  not_isMSTDSet_union_two_ap (-6) (1 / 2) 3 (1 / 2) 2 3
    (by norm_num) (by norm_num) (by norm_num)

-- Either end can be a singleton, or both can be singletons.
example : ¬ IsMSTDSet (realAPSet (-100) 0 1 ∪ realAPSet 2 8 3) :=
  not_isMSTDSet_union_two_ap (-100) 2 1 3 0 8 (by norm_num) (by norm_num) (by norm_num)

example : ¬ IsMSTDSet (realAPSet 2 8 3 ∪ realAPSet 100 0 1) :=
  not_isMSTDSet_union_two_ap 2 100 3 1 8 0 (by norm_num) (by norm_num) (by norm_num)

example : ¬ IsMSTDSet (realAPSet (-1) 0 5 ∪ realAPSet 0 0 2) :=
  not_isMSTDSet_union_two_ap (-1) 0 5 2 0 0 (by norm_num) (by norm_num) (by norm_num)

end MetaMathlibExt
