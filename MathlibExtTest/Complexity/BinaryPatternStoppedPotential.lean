/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.BinaryPatternStoppedPotential
public meta import MathlibExt.Complexity.BinaryPatternStoppedPotential

open PatternStake
#guard bank [true,false,true] [true,false,true] == 10
#guard bank [false,false,false] [false,false,false] == 14
#guard stopped [true] 2 [] == (6,6)
