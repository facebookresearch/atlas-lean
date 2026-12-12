/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.GridLineEditDirectory
public meta import CSLibExt.Computability.Machines.GridLineEditDirectory

open GridEdit
private def l : List ((Int × Int) × Nat) := [((0,-1),5),((1,0),7),((2,0),9)]
#guard update (.erase true 1) l == [((0,-1),5),((1,0),9)]
#guard update (.insert false 0) l == [((0,-1),5),((1,1),7),((2,1),9)]
#guard origin [.insert true 0] (0,7) == none
