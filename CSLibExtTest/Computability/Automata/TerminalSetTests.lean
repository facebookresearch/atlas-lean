/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.TerminalSetTests
public meta import CSLibExt.Computability.Automata.TerminalSetTests

open TerminalTests
private def M := relationMachine false
private def kill : Bool → Set Bool := fun _ => ∅
example : [kill] ∈ (detector M (· = ∅)).accepts := by
  change M.stepSet {false} kill = ∅; rw [NFA.stepSet_singleton]; rfl
example : [] ∉ (detector M (· = ∅)).accepts := by change ¬({false} : Set Bool) = ∅; simp
example : [] ∈ (detector M (M.accept ⊆ ·)).accepts := Set.empty_subset _
example := regular_tests M
