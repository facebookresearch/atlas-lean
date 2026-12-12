/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.StaticTransitionSupportAntichain
public meta import CSLibExt.Computability.Automata.StaticTransitionSupportAntichain

open StaticRuns
private def M : NFA Bool Bool := ⟨fun q a => {q && a},{true},{false}⟩
example :
    false ∈ (masked M {(true,false,false),(false,false,false)}).evalFrom {true} [false,false] := by
  simp [NFA.evalFrom_cons,masked,M,NFA.stepSet]
private instance : DecidablePred (· ∈ M.accept) := fun q => inferInstanceAs (Decidable (q=false))
private instance (q a : Bool) : DecidablePred (· ∈ M.step q a) :=
  fun r => inferInstanceAs (Decidable (r=(q && a)))
#guard family M [true,true,false] true == {{(true,true,true),(true,false,false)}}
#guard family M [] true == ∅
