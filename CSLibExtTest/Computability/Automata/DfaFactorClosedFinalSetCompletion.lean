/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.DfaFactorClosedFinalSetCompletion
public meta import CSLibExt.Computability.Automata.DfaFactorClosedFinalSetCompletion

open FactorFinals
private def lastBit : DFA Bool Bool := ⟨fun _ a => a,false,∅⟩
example : ¬Closed lastBit {true} := by
  intro h; have e := h [] [] [true] (show true ∈ ({true} : Set Bool) from rfl); contradiction
example : Closed lastBit Set.univ := by intro _ _ _ _; trivial
