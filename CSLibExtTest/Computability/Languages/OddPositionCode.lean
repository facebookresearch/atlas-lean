/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.OddPositionCode
public meta import CSLibExt.Computability.Languages.OddPositionCode

open OddPositionCode
#guard decode [true,false,true,true,true] == some ([false,true],true)
#guard decode [true,true,false] == none
#guard encode [false,true] false == [true,false,true,true]
#guard machine.eval [true,false,true] == 1
#guard machine.eval [false,true,true] == 2
