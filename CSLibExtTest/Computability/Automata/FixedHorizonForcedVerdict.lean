/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.FixedHorizonForcedVerdict
public meta import CSLibExt.Computability.Automata.FixedHorizonForcedVerdict

open ForcedWindow
private def seen : DFA Bool Bool := ⟨fun q b => q || b,false,{true}⟩
private instance : DecidablePred (· ∈ seen.accept) := fun q => inferInstanceAs (Decidable (q=true))
#guard stop seen false [false,true,false,false] == 2
#guard stop seen false [false,false,false] == 3
#guard forced seen 4 true == some true
