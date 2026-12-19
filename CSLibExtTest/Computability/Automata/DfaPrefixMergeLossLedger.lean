/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.DfaPrefixMergeLossLedger
public meta import CSLibExt.Computability.Automata.DfaPrefixMergeLossLedger

open MergeClock
private def m : DFA Bool Bool := ⟨fun q a => q && a,true,Set.univ⟩
#guard clock m Finset.univ [true,false,false] id == [0,2,0]
#guard clock m {true} [false] id == [0]
example : (clock m Finset.univ [true,false,false] id).sum=2 := by decide
private def n : DFA Bool (Fin 3) := ⟨fun q a => if a then 0 else if q=2 then 2 else 0,0,Set.univ⟩
#guard clock n Finset.univ [false,true] id == [2,4]
