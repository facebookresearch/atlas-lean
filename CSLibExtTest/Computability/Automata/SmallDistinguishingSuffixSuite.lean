/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.SmallDistinguishingSuffixSuite
public meta import CSLibExt.Computability.Automata.SmallDistinguishingSuffixSuite

open SuffixSuite
private def toggle : DFA Unit Bool := ⟨fun q _ => !q,false,{true}⟩
private instance : DecidablePred (· ∈ toggle.accept) :=
  fun b => inferInstanceAs (Decidable (b=true))
#guard signature toggle [[],[()]] false == [false,true]
#guard signature toggle [[],[()]] true == [true,false]
