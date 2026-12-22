/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.ShortBurstTagDisplacementInverse
public meta import CSLibExt.Algorithms.Lean.Probability.ShortBurstTagDisplacementInverse

open BurstRanks
#guard read [(1,2)] 1 == (1,0)
#guard read [(1,2)] 3 == (0,2)
