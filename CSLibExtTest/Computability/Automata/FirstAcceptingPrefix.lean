/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.FirstAcceptingPrefix
public meta import CSLibExt.Computability.Automata.FirstAcceptingPrefix

open FirstAccept

private def m : DFA Bool Bool := ⟨fun _ x => x,false,{true}⟩
private instance : DecidablePred (· ∈ m.accept) := fun q => inferInstanceAs (Decidable (q = true))
#guard (monitor m).eval [false,false,true] == some true
#guard (monitor m).eval [false,true,true] == none
#guard (monitor m).eval [] == some false
#guard (monitor m).eval [true,false] == none
example : (monitor m).accepts = minimal m.accepts := language _
