/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.FirstAppearanceCalendarMultisetFibers
public meta import CSLibExt.Algorithms.Lean.Probability.FirstAppearanceCalendarMultisetFibers

open FirstCalendar
#guard (rows {1,3,4} [(2,1),(0,2)]).card == 2
#guard product {1,3,4} 0 [(2,1),(0,2)] == 2
#guard (rows {1,3,4} [(4,1),(0,2)]).card == 0
#guard [{2,3},{0,1,4}] ∈ rows {1,3,4} [(2,1),(0,2)]
#guard [{2,4},{0,1,3}] ∈ rows {1,3,4} [(2,1),(0,2)]
#guard [{1,2},{0,3,4}] ∉ rows {1,3,4} [(2,1),(0,2)]
