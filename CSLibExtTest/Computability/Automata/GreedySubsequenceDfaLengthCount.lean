/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.GreedySubsequenceDfaLengthCount
public meta import CSLibExt.Computability.Automata.GreedySubsequenceDfaLengthCount

open SubseqDfa
private def m : DFA Bool Bool := ⟨fun _ a => a,false,{true}⟩
private instance : DecidablePred (· ∈ m.accept) := fun q => inferInstanceAs (Decidable (q=true))
#guard count m 2 [false,true,true] false == 2
#guard count m 3 [true,true] false == 0
#guard replay [true,false] [false,true,true] == none
