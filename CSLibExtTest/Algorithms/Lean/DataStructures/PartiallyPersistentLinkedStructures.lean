/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DataStructures.PartiallyPersistentLinkedStructures

/-! # Publishing and reading partially persistent snapshots -/

namespace Cslib.Algorithms.Lean.PartiallyPersistentLinkedStructures

private abbrev model := partiallyPersistentRepresentation Bool 1 1 1
private abbrev Snap := Snapshot Bool 1 1 1
private abbrev Op := OperationState Bool 1 1 1

private def initialSnapshot : Snap := emptySnapshot Bool 1 1 1

private def before : Op := ⟨initialSnapshot, ∅⟩

private def created : Op :=
  { snapshot := { initialSnapshot with
      nodes := Function.update initialSnapshot.nodes 0 (some ⟨fun _ => true, fun _ => none⟩) }
    accessed := insert 0 ∅ }

private theorem create_legal : Operation Bool 1 1 1 true initialSnapshot created := by
  refine Relation.ReflTransGen.single ?_
  exact Step.create (Info := Bool) (informationFields := 1) (pointerFields := 1)
    (entries := 1) (writable := true) (s := before)
    (a := 0) (values := fun _ => true) rfl rfl

example : initialSnapshot.nodes 0 = none ∧
    created.snapshot.nodes 0 = some ⟨fun _ => true, fun _ => none⟩ ∧
    created.snapshot.entry (0 : Fin 1) = none := by
  simp [created, initialSnapshot, emptySnapshot]

-- Version zero remains readable without changing the state after publishing version one.
-- A write to that old version and a read of a version not yet published are both disallowed.
example : ∃ r : model.State,
    model.latest r = 1 ∧ model.view r 0 = some initialSnapshot ∧
    model.view r 1 = some created.snapshot ∧ model.access r 0 before r ∧
    (¬ ∃ r' : model.State, model.update r 0 created r') ∧
    (¬ ∃ r' : model.State, model.access r 2 before r') := by
  have hstart : model.view model.initial (model.latest model.initial) = some initialSnapshot := by
    rw [model.initial_latest]
    exact model.version_zero model.initial
  obtain ⟨r, h⟩ := model.update_available model.initial initialSnapshot created hstart create_legal
  obtain ⟨_, _, hi, hnew, hold⟩ :=
    (model.update_spec model.initial (model.latest model.initial) created r).1 h
  have hi' : model.latest r = 1 := by simpa only [model.initial_latest] using hi
  have hnew' : model.view r 1 = some created.snapshot := by
    simpa only [model.initial_latest] using hnew
  have hold' : model.view r 0 = some initialSnapshot :=
    (hold 0 (Nat.zero_le _)).trans (model.version_zero model.initial)
  refine ⟨r, hi', hold', hnew', ?_, ?_, ?_⟩
  · exact (model.access_spec r 0 before r).2
      ⟨rfl, initialSnapshot, hold', Relation.ReflTransGen.refl⟩
  · rintro ⟨r', h'⟩
    have hv := ((model.update_spec r 0 created r').1 h').1
    rw [hi'] at hv
    cases hv
  · rintro ⟨r', h'⟩
    obtain ⟨_, s, hv, _⟩ := (model.access_spec r 2 before r').1 h'
    have hv' := (model.existing_versions r 2).1 ⟨s, hv⟩
    rw [hi'] at hv'
    omega

end Cslib.Algorithms.Lean.PartiallyPersistentLinkedStructures
