/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.OverlapCopyTapePeriodicity
public meta import CSLibExt.Computability.Machines.OverlapCopyTapePeriodicity

open CopyTape
private def tape (x : Int) := x
#guard forward 0 2 5 tape 6 == 0
#guard backward 0 2 5 tape 6 == 4
#guard forward (-2) 3 2 tape 2 == -1
#guard backward 1 2 0 tape 5 == 5
example : forward (-1) 2 6 (fun i : Int => i%2)=backward (-1) 2 6 (fun i : Int => i%2) := by
  apply ((snapshot _ _ _ _ (by decide)).2.2).2; intro i _; omega
