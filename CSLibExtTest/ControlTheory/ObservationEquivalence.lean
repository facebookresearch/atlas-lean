/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ControlTheory.ObservationEquivalence

open ControlTheory

private def blink : Cslib.FLTS (Bool × Bool) Bool :=
  ⟨fun p u => (if u then !p.1 else p.1, !p.2)⟩

-- The states differ in their hidden flag but agree on every output under common inputs.
example : ObservationEquivalent blink Prod.fst (false, false) (false, true) := by
  apply ObservationEquivalent.of_relation (R := fun p q : Bool × Bool => p.1 = q.1)
  · intro p q h
    exact h
  · intro p q h u
    change (if u then !p.1 else p.1) = (if u then !q.1 else q.1)
    rw [h]
  · rfl

private def reveal : Cslib.FLTS (Bool × Bool) Bool :=
  ⟨fun p u => (if u then p.2 else p.1, p.2)⟩

-- Equal current readings do not suffice: a true input reveals the hidden flag.
example : ¬ ObservationEquivalent reveal Prod.fst (false, false) (false, true) := by
  intro h
  have hbad : false = true := (h.step true).1
  exact Bool.noConfusion hbad

private def noInputs : Cslib.FLTS Bool Empty := ⟨fun _ u => nomatch u⟩

-- All common-stream tests are vacuous, but the current observation still distinguishes states.
example : (∀ input : ℕ → Empty, observations noInputs id false input =
    observations noInputs id true input) ∧ ¬ ObservationEquivalent noInputs id false true := by
  refine ⟨fun input => (input 0).elim, ?_⟩
  intro h
  exact Bool.noConfusion h.1
