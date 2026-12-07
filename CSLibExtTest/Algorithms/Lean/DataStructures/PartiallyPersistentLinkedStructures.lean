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
private def trueNode : Node Bool 1 1 := ⟨fun _ => true, fun _ => none⟩

private def created : Op :=
  { snapshot := { initialSnapshot with
      nodes := Function.update initialSnapshot.nodes 0 (some trueNode) }
    accessed := insert 0 ∅ }

private theorem create_legal : Operation Bool 1 1 1 true initialSnapshot created := by
  refine Relation.ReflTransGen.single ?_
  exact Step.create (Info := Bool) (informationFields := 1) (pointerFields := 1)
    (entries := 1) (writable := true) (s := before)
    (a := 0) (values := fun _ => true) rfl rfl

example : initialSnapshot.nodes 0 = none ∧
    created.snapshot.nodes 0 = some trueNode ∧ created.snapshot.entry 0 = none := by
  simp [created, initialSnapshot, emptySnapshot]

private def linked : Op :=
  { created with snapshot := { created.snapshot with
      entry := Function.update created.snapshot.entry 0 (some 0) } }

-- Allocation permits linking the new address without a separate access or operation.
private theorem linked_legal : Operation Bool 1 1 1 true initialSnapshot linked := by
  refine Relation.ReflTransGen.tail create_legal ?_
  exact Step.writeEntry (Info := Bool) (informationFields := 1) (pointerFields := 1)
    (entries := 1) (writable := true) (s := created) (e := 0) (target := some 0) rfl
    (Or.inr ⟨0, rfl, by simp [created]⟩)

private def traversal (s : Snap) : Op := ⟨s, insert 0 ∅⟩

private theorem visit (s : Snap) (n : Node Bool 1 1) (writable : Bool)
    (hentry : s.entry 0 = some 0) (hnode : s.nodes 0 = some n) :
    Step Bool 1 1 1 writable ⟨s, ∅⟩ (traversal s) :=
  Step.entry (Info := Bool) (informationFields := 1) (pointerFields := 1)
    (entries := 1) (writable := writable) (s := ⟨s, ∅⟩) (e := 0) (a := 0) (n := n)
    hentry hnode

private theorem visitLinked (writable : Bool) :
    Step Bool 1 1 1 writable ⟨linked.snapshot, ∅⟩ (traversal linked.snapshot) :=
  visit linked.snapshot trueNode writable (by simp [linked]) (by simp [linked, created])

private def falseNode : Node Bool 1 1 :=
  { trueNode with information := Function.update trueNode.information 0 false }

private def changed : Op :=
  { traversal linked.snapshot with snapshot := { linked.snapshot with
      nodes := Function.update linked.snapshot.nodes 0 (some falseNode) } }

-- A new operation must follow the entry again before it can write the node's field.
private theorem changed_legal : Operation Bool 1 1 1 true linked.snapshot changed := by
  refine Relation.ReflTransGen.tail (Relation.ReflTransGen.single (visitLinked true)) ?_
  exact Step.information (Info := Bool) (informationFields := 1) (pointerFields := 1)
    (entries := 1) (writable := true) (s := traversal linked.snapshot) (a := 0)
    (n := trueNode) (f := 0) (value := false) rfl (by simp [traversal])
    (by simp [traversal, linked, created])

private theorem visitChanged : Operation Bool 1 1 1 false changed.snapshot
    (traversal changed.snapshot) :=
  Relation.ReflTransGen.single <| visit changed.snapshot falseNode false
    (by simp [changed, linked]) (by simp [changed])

private def observedValue (o : Op) : Option Bool := do
  let addr ← o.snapshot.entry 0
  let n ← o.snapshot.nodes addr
  return n.information 0

private theorem read_v1_value : observedValue (traversal linked.snapshot) = some true := by
  simp [observedValue, traversal, linked, created, trueNode]

private theorem read_v2_value : observedValue (traversal changed.snapshot) = some false := by
  simp [observedValue, traversal, changed, linked, falseNode]

private theorem read_step_preserves {src dst : Op} (h : Step Bool 1 1 1 false src dst) :
    dst.snapshot = src.snapshot := by
  cases h <;> first | rfl | contradiction

private theorem read_preserves {start : Snap} {finish : Op}
    (h : Operation Bool 1 1 1 false start finish) : finish.snapshot = start := by
  change Relation.ReflTransGen (Step Bool 1 1 1 false) ⟨start, ∅⟩ finish at h
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact (read_step_preserves hstep).trans ih

-- Both traversals use the same persistent state as input and output but see different values.
example : ∃ r₁ r₂ : model.State,
    model.update model.initial 0 linked r₁ ∧ model.update r₁ 1 changed r₂ ∧
    model.access r₂ 1 (traversal linked.snapshot) r₂ ∧
    model.access r₂ 2 (traversal changed.snapshot) r₂ ∧
    observedValue (traversal linked.snapshot) = some true ∧
    observedValue (traversal changed.snapshot) = some false ∧
    (¬ ∃ r' : model.State, model.update r₂ 0 linked r') ∧
    (¬ ∃ r' : model.State, model.access r₂ 3 before r') ∧
    (¬ ∃ r' : model.State, model.access r₂ 1 (traversal changed.snapshot) r') := by
  have start : model.view model.initial (model.latest model.initial) = some initialSnapshot := by
    rw [model.initial_latest]
    exact model.version_zero model.initial
  obtain ⟨r₁, upd₁⟩ :=
    model.update_available model.initial initialSnapshot linked start linked_legal
  obtain ⟨_, _, hv₁, hs₁, _⟩ :=
    (model.update_spec model.initial (model.latest model.initial) linked r₁).1 upd₁
  have latest₁ : model.latest r₁ = 1 := by simpa only [model.initial_latest] using hv₁
  have view₁ : model.view r₁ (model.latest r₁) = some linked.snapshot := by rw [hv₁]; exact hs₁
  obtain ⟨r₂, upd₂⟩ := model.update_available r₁ linked.snapshot changed view₁ changed_legal
  obtain ⟨_, _, hv₂, hs₂, hold⟩ := (model.update_spec r₁ (model.latest r₁) changed r₂).1 upd₂
  have latest₂ : model.latest r₂ = 2 := by simpa only [latest₁] using hv₂
  have at₁ : model.view r₂ 1 = some linked.snapshot := by
    have hle : 1 ≤ model.latest r₁ := by
      simpa only [latest₁] using (show (1 : ℕ) ≤ 1 from le_rfl)
    exact (hold 1 hle).trans (by simpa only [latest₁] using view₁)
  have at₂ : model.view r₂ 2 = some changed.snapshot := by simpa only [latest₁] using hs₂
  refine ⟨r₁, r₂, ?_, ?_, ?_, ?_, read_v1_value, read_v2_value, ?_, ?_, ?_⟩
  · simpa only [model.initial_latest] using upd₁
  · simpa only [latest₁] using upd₂
  · exact (model.access_spec r₂ 1 (traversal linked.snapshot) r₂).2
      ⟨rfl, linked.snapshot, at₁, Relation.ReflTransGen.single (visitLinked false)⟩
  · exact (model.access_spec r₂ 2 (traversal changed.snapshot) r₂).2
      ⟨rfl, changed.snapshot, at₂, visitChanged⟩
  · rintro ⟨r', h⟩
    have hv := ((model.update_spec r₂ 0 linked r').1 h).1
    rw [latest₂] at hv
    cases hv
  · rintro ⟨r', h⟩
    obtain ⟨_, s, hs, _⟩ := (model.access_spec r₂ 3 before r').1 h
    have hv := (model.existing_versions r₂ 3).1 ⟨s, hs⟩
    rw [latest₂] at hv
    omega
  · rintro ⟨r', h⟩
    obtain ⟨_, s, hs, hop⟩ := (model.access_spec r₂ 1 (traversal changed.snapshot) r').1 h
    have heq : s = linked.snapshot := Option.some.inj (hs.symm.trans at₁)
    subst s
    have hval := congrArg (fun snap => observedValue (traversal snap)) (read_preserves hop)
    change observedValue (traversal changed.snapshot) = observedValue (traversal linked.snapshot)
      at hval
    rw [read_v2_value, read_v1_value] at hval
    cases hval

-- A zero-step update can append a copy of the current snapshot.
example (r : model.State) (s : Snap) (h : model.view r (model.latest r) = some s) :
    ∃ r' : model.State, model.update r (model.latest r) ⟨s, ∅⟩ r' ∧
      model.view r' (model.latest r + 1) = some s := by
  obtain ⟨r', hup⟩ := model.update_available r s ⟨s, ∅⟩ h Relation.ReflTransGen.refl
  exact ⟨r', hup, ((model.update_spec r (model.latest r) ⟨s, ∅⟩ r').1 hup).2.2.2.1⟩

end Cslib.Algorithms.Lean.PartiallyPersistentLinkedStructures
