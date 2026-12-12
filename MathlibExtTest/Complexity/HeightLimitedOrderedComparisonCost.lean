/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.HeightLimitedOrderedComparisonCost
public meta import MathlibExt.Complexity.HeightLimitedOrderedComparisonCost

open OrderedProbe
#guard best 1 [0,0,0] == none
#guard best 2 [7,1,1] == some 11
#guard best 0 [0] == some 0
