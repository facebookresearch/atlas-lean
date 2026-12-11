/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.RadixFourPowerCost
public meta import MathlibExt.Complexity.RadixFourPowerCost

open WindowPower
#guard binary (2 : ZMod 11) (1,0) [(true,true),(true,true)] == (10,8)
#guard window (2 : ZMod 11) 4 8 (1,2) [(true,true),(true,true)] == (10,8)
#guard window (2 : ZMod 11) 4 8 (1,2) [] == (1,2)
