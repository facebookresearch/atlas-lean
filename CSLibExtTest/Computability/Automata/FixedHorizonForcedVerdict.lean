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
#guard forced seen 3 false == none
#guard stop seen false [] == 0
example : ∀ z : List Bool, z.length = 2 → decide (seen.evalFrom true z ∈ seen.accept) = true :=
  (forced_eq_some_iff seen 2 true true).1 (by decide)
