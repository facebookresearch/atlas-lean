/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.AcceptedLayerWordUnranking
public meta import CSLibExt.Computability.Automata.AcceptedLayerWordUnranking

open WordUnrank
private def lastBit : DFA Bool Bool := ⟨fun _ b => b,false,{true}⟩
private instance instLastBitAccept : DecidablePred (· ∈ lastBit.accept) :=
  fun b => inferInstanceAs (Decidable (b=true))
#guard selectWord lastBit 3 false 2 == some [true,false,true]
#guard selectWord lastBit 3 false 4 == none
#guard rank lastBit false [true,false,true] == some 2
