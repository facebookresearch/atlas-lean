/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.SynchronousSuffixMarking
public meta import CSLibExt.Computability.Automata.SynchronousSuffixMarking

open SuffixMarks
private def M : DFA Bool Nat := ⟨fun n _ => n-1,2,{0}⟩
private instance : DecidablePred (· ∈ M.accept) := fun n => inferInstanceAs (Decidable (n=0))
#guard !(mark M [true,false] 0 1 2)
#guard mark M [true,false] 1 1 2
#guard !(mark M [true,false] 4 2 2)
