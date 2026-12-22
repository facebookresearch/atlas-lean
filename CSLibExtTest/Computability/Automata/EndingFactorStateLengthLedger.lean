/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.EndingFactorStateLengthLedger
public meta import CSLibExt.Computability.Automata.EndingFactorStateLengthLedger

open FactorLedger
private def m : DFA Bool Bool := ⟨fun q b => xor q b,false,{true}⟩
#guard ([true,false,true].foldl (advance m) (fun _ => (0,0))) true == (2,3)
#guard (endings ([] : List Nat)).isEmpty
