/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.FixedWidthPulseQueryCapacity
public meta import CSLibExt.Complexity.BooleanFunctions.FixedWidthPulseQueryCapacity

open PulseSearch
#guard cap 3 4 == 10
#guard cap 1 4 == 5

example : solves 2 3 (Finset.Ico 7 13) ∧ ¬solves 2 3 (Finset.Ico 7 14) := by
  constructor
  · exact ((capacity 2 3).2 7 6).2 (by decide)
  · exact fun h => (by decide : ¬7≤cap 2 3) (((capacity 2 3).2 7 7).1 h)
