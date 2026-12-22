/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.DyadicRangeCoverExtremum
public meta import CSLibExt.Computability.Languages.DyadicRangeCoverExtremum

open RangeFragments
#guard pieces 1 15 4 0 == 6
#guard pieces 0 16 4 0 == 1
#guard pieces 3 3 4 0 == 0
#guard pieces 0 7 3 0 == 3
#guard pieces 5 12 4 0 == 3
example : IsLeast {c | Cover 1 15 4 0 c} 6 := (optimum 1 15 4 0).1
