/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.RightwardBlankCycle
public meta import CSLibExt.Computability.Machines.RightwardBlankCycle

open RightwardCycle
private def δ (q : Fin 4) (b : Bool) : Action (Fin 4) Bool :=
  if b then .halt else if q = 3 then .left else .right (q+1) true
#guard check δ false 0 []
#guard !(check δ false 0 [false,true])
#guard check δ false 0 [false,false,false,false]
#guard !(check (fun q _ => Action.right (!q) true) false false [true])
