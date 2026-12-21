/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.DfaBurstCutVerdictScan
public meta import CSLibExt.Computability.Automata.DfaBurstCutVerdictScan

open BurstScan
private def m : DFA Bool Bool := ⟨fun _ a => a,false,{true}⟩
private instance : DecidablePred (· ∈ m.accept) := fun q => inferInstanceAs (Decidable (q=true))
#guard ledger m [true] false (fun _ => 0) == 2
#guard ledger m [] false (fun _ => 0) == 0
private def countCuts (w : List Bool) :=
  let rows := tables m w
  scan m rows.2 rows.1 false (fun _ => 0)
#guard countCuts [false,true] == 4
#guard countCuts [true,false,true] == 8
#guard countCuts [] == 0
