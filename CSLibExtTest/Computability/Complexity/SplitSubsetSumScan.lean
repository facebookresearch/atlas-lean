/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.SplitSubsetSumScan
public meta import CSLibExt.Computability.Complexity.SplitSubsetSumScan

import Mathlib.Algebra.Order.Ring.Int
open SplitSubset
#guard scan (2:Int) [-5,0,7] [4,2,-1] == (true,3)
#guard scan (20:Int) [1,1,1] [4,0] == (false,3)
#guard sums ([-2,2]:List Int) == [0,2,-2,0]
