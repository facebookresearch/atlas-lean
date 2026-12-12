/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.SharedTollRunStabilityRadius
public meta import CSLibExt.Computability.Automata.SharedTollRunStabilityRadius

open RunRadius
private def features (r : Bool) (j : Fin 2) : Rat := if r && j=0 then 3 else 1
#guard exposure features (fun _ => 2) false true == 4
#guard exposure features (fun _ => 2) true true == 0
private def M : DFA Bool Unit := ⟨fun _ _ => (),(),Set.univ⟩
#guard log M (fun _ b => b) () [true,false,true] == [true,false,true]
#guard cost (fun r => if r then 8 else 0) features (fun j => if j=0 then -4 else 0) false ==
  cost (fun r => if r then 8 else 0) features (fun j => if j=0 then -4 else 0) true
