/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Foundations.Semantics.LTS.DataRefinement

/-! # Tests for the collected data-refinement statement -/

set_option autoImplicit false

namespace CSLibExtTest.Foundations.Semantics.LTS.DataRefinement

open Cslib

private abbrev Label := Bool × Bool × Bool

-- The operation flips the bit and returns its old value. The invariant excludes `none`.
private def flip (b : Bool) : Label := (true, true, b)

private def rejected : Label := (false, true, false)

private def concrete : LTS (Option Bool) Label where
  Tr s label t := match s with
    | some b => t = some (!b) ∧ label = flip b
    | none => t = none ∧ label = rejected

private def abstractBit : LTS Bool Label where
  Tr s label t := t = !s ∧ label = flip s

private def invariant : Set (Option Bool) := {s | ∃ b, s = some b}

private def concreteInit : Set (Option Bool) := {some false}

private def abstractInit : Set Bool := {false}

private def refinement :
    LTS.ForwardRefinement concrete abstractBit concreteInit abstractInit invariant where
  mapState s := s.val.getD false
  initial_mem s hs := by
    change s = some false at hs
    exact ⟨false, hs⟩
  initial_map s hs := by
    change s = some false at hs
    subst s
    rfl
  step_mem := by
    rintro s t label ⟨b, rfl⟩ h
    exact ⟨!b, h.1⟩
  step_map := by
    rintro s t label ⟨b, rfl⟩ h
    change t = some (!b) ∧ label = flip b at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩

-- The collected statement gives trace inclusion, the finite-execution map and the infinite-execution
-- map for this refinement.
example : concrete.tracesFrom concreteInit ⊆ abstractBit.tracesFrom abstractInit :=
  (LTS.ForwardRefinement.dataRefinement refinement).1

example {ss : ωSequence (Option Bool)} {labels : ωSequence Label} (h0 : ss 0 ∈ concreteInit)
    (h : concrete.OmegaExecution ss labels) : ∃ hss : ∀ i, ss i ∈ invariant,
      refinement.mapState ⟨ss 0, hss 0⟩ ∈ abstractInit ∧
        abstractBit.OmegaExecution
          (⟨fun i => refinement.mapState ⟨ss i, hss i⟩⟩ : ωSequence Bool) labels :=
  (LTS.ForwardRefinement.dataRefinement refinement).2.2 h0 h

end CSLibExtTest.Foundations.Semantics.LTS.DataRefinement
