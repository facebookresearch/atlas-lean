/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.RotatedBlockClosedRunDrift
public meta import CSLibExt.Computability.Automata.RotatedBlockClosedRunDrift

open ClosedRotate
private def m : DFA Bool Bool := ⟨fun _ a => a,false,{true}⟩
#guard m.evalFrom true (block [false,true] 2)
#guard !(m.evalFrom false (block [true,false] 2))
#guard toll m (fun q a => if q && !a then -2 else 1) true [false,true] == -1
example : toll m (fun q a => if q && !a then -2 else 1) true [false,true]=
    toll m (fun q a => if q && !a then -2 else 1) false [true,false] := by decide
