/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.AllCutDfaRotationVerdicts
public meta import CSLibExt.Computability.Automata.AllCutDfaRotationVerdicts

open RotateTable
private def m : DFA Bool Bool := ⟨fun _ a => a,false,{true}⟩
#guard scan m id [true,false,false] (suffixes m [true,false,false]).2 == [false,true,false,false]
#guard scan m id [] (suffixes m []).2 == [false]
