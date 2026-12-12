/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.SeparationLogic.InductiveEntailment

/-!
# Tests for separation-logic inductive entailment
-/

namespace Cslib.SeparationLogic.InductiveEntailment

private def unary : PredicateSymbol := ⟨0, 1⟩

private def cellRule : Rule where
  symbol := unary
  parameters := [0]
  body := [.pointsTo 0 [none]]

example : cellRule.WellFormed 1 := by
  rw [Rule.wellFormed_iff]
  refine ⟨rfl, by decide, ?_⟩
  intro atom occurrence
  simp [cellRule] at occurrence
  subst atom
  exact Atom.wellFormed_pointsTo_iff.mpr rfl

example : cellRule.Progressing 1 := by
  rw [Rule.progressing_iff]
  refine ⟨[none], Rule.progressingWith_iff.mpr ?_⟩
  refine ⟨0, [], [], [], rfl, rfl, rfl, ?_⟩
  simp

example : cellRule.Connected 1 := by
  rw [Rule.connected_iff]
  refine ⟨[none], Rule.progressingWith_iff.mpr ?_, ?_⟩
  · refine ⟨0, [], [], [], rfl, rfl, rfl, ?_⟩
    simp
  · intro symbol arguments occurrence
    simp [cellRule] at occurrence

end Cslib.SeparationLogic.InductiveEntailment
