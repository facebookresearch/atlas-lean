/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.SentinelWitnessIndex
public meta import CSLibExt.Computability.Complexity.SentinelWitnessIndex

open WitnessIndex
#guard readRank 3 8 == some [false,false,false]
#guard readRank 3 1 == some []
#guard readRank 3 16 == none
#guard rank [true,false] == 5
