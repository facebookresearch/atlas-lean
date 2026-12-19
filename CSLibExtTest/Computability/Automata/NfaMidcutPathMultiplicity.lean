/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.NfaMidcutPathMultiplicity
public meta import CSLibExt.Computability.Automata.NfaMidcutPathMultiplicity

open RunSlice
private def m : NFA Unit Bool := ⟨fun _ _ => Set.univ,{false},{true}⟩
private instance (s : Bool) (a : Unit) : DecidablePred (· ∈ m.step s a) := fun _ => isTrue trivial
#guard paths m [(),(),()] false true == 4
#guard paths m [] false true == 0
