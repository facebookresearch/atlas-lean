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

-- `[true, false, true]` is accepted by `m`, but its prefix `[true]` already is: the monitor
-- enters `none` on the second letter and stays there.
#guard m.eval [true,false,true] == true
#guard (monitor m).eval [true] == some true
#guard (monitor m).eval [true,false] == none
#guard (monitor m).eval [true,false,true] == none

-- An accepting initial state: the monitor accepts `[]` and rejects `[true]`, which the original
-- automaton accepts, because the empty prefix is already accepted.
private def m₀ : DFA Bool Bool := ⟨fun _ x => x,true,{true}⟩
private instance : DecidablePred (· ∈ m₀.accept) := fun q => inferInstanceAs (Decidable (q = true))
#guard (monitor m₀).eval [] == some true
#guard m₀.eval [true] == true
#guard (monitor m₀).eval [true] == none
example : [] ∈ minimal m₀.accepts ∧ [true] ∉ minimal m₀.accepts := by
  rw [← language]
  exact ⟨⟨true, rfl, rfl⟩, by rintro ⟨q, hq, -⟩; cases hq⟩
