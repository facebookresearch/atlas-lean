/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Foundations.Semantics.LTS.Basic

/-!
# Independence and ample sets for partial-order reduction

Partial-order reduction prunes interleavings of independent actions. Two actions are
independent when, in every state where both can fire, neither disables the other and firing
them in either order reaches the same state. A stutter action never changes the observable
labeling of the states it connects.

The definitions below follow J.-P. Katoen, Model Checking, Lecture 17: Partial-Order
Reduction (RWTH Aachen, Winter 2019/20), after Baier and Katoen, Principles of Model
Checking, Chapter 8.

## Main definitions

* `Independent` is the co-enabled diamond predicate for two actions.
* `IsStutterAction` marks actions preserving the observation map.
* `AmpleSystem` bundles a finite deterministic system with initials and labeling.
* `AmpleSystem.reduced` restricts transitions to the ample selection.
* `AmpleSystem.ReducedReachable` collects states reachable by reduced steps.
* `AmpleSystem.CondA1`, `AmpleSystem.CondA2`, `AmpleSystem.CondA3`,
  `AmpleSystem.CondA4` state the four ample-set conditions.
* `AmpleSystem.AmpleConditions` is their conjunction.

## References

* J.-P. Katoen, *Model Checking*, Lecture 17: Partial-Order Reduction (RWTH Aachen, Winter
  2019/20), after Baier and Katoen, *Principles of Model Checking*, Chapter 8.
-/

@[expose] public section

namespace Cslib.LTS

/-- Two actions are independent when, from every state where both are enabled, each remains
enabled after the other and the two orders reach a common state. The condition is symmetric;
no irreflexivity is imposed, a self-looping action may be independent of itself. -/
def Independent {State Act : Type*} (lts : LTS State Act) (a b : Act) : Prop :=
  ∀ s sa sb, lts.Tr s a sa → lts.Tr s b sb → ∃ u, lts.Tr sa b u ∧ lts.Tr sb a u

theorem Independent.symm {State Act : Type*} {lts : LTS State Act} {a b : Act}
    (h : Independent lts a b) : Independent lts b a :=
  fun s sa sb ha hb =>
    let ⟨u, hub, hau⟩ := h s sb sa hb ha
    ⟨u, hau, hub⟩

/-- One-step commutation of independent actions: the defining diamond of independence, named
for direct use. -/
theorem independent_commute {State Act : Type*} {lts : LTS State Act} {a b : Act}
    (h : Independent lts a b) {s sa sb : State} (ha : lts.Tr s a sa)
    (hb : lts.Tr s b sb) : ∃ u, lts.Tr sa b u ∧ lts.Tr sb a u :=
  h s sa sb ha hb

/-- Independence preserves enabledness of each action across the other. -/
theorem independent_hasOutLabel {State Act : Type*} {lts : LTS State Act} {a b : Act}
    (h : Independent lts a b) {s sa : State} (ha : lts.Tr s a sa)
    (hb : lts.HasOutLabel s b) : lts.HasOutLabel sa b := by
  obtain ⟨sb, hb⟩ := hb
  obtain ⟨u, hub, -⟩ := h s sa sb ha hb
  exact ⟨u, hub⟩

/-- Under action determinism, independence is the successor-function condition:
wherever both actions are enabled, each stays enabled after the other and the
two composites end at the same state. -/
theorem independent_iff {State Act : Type*} (lts : LTS State Act) [lts.Deterministic]
    (a b : Act) :
    Independent lts a b ↔
      ∀ s sa sb, lts.Tr s a sa → lts.Tr s b sb →
        (∃ u, lts.Tr sa b u) ∧ (∃ u, lts.Tr sb a u) ∧
          ∀ u₁ u₂, lts.Tr sa b u₁ → lts.Tr sb a u₂ → u₁ = u₂ := by
  constructor
  · intro h s sa sb ha hb
    obtain ⟨u, hub, hau⟩ := h s sa sb ha hb
    refine ⟨⟨u, hub⟩, ⟨u, hau⟩, ?_⟩
    intro u₁ u₂ h1 h2
    have e1 : u = u₁ := Deterministic.eq_of_tr hub h1
    have e2 : u = u₂ := Deterministic.eq_of_tr hau h2
    exact e1.symm.trans e2
  · intro h s sa sb ha hb
    obtain ⟨⟨u₁, h1⟩, ⟨u₂, h2⟩, huniq⟩ := h s sa sb ha hb
    have heq : u₁ = u₂ := huniq u₁ u₂ h1 h2
    subst heq
    exact ⟨_, h1, h2⟩

/-- An action is a stutter action when every one of its transitions preserves the observation. -/
def IsStutterAction {State Act : Type*} (lts : LTS State Act) {AP : Type*}
    (L : State → Set AP) (a : Act) : Prop :=
  ∀ s t, lts.Tr s a t → L s = L t

theorem IsStutterAction.apply {State Act AP : Type*} {lts : LTS State Act}
    {L : State → Set AP} {a : Act} (h : IsStutterAction lts L a) {s t : State}
    (hst : lts.Tr s a t) : L s = L t :=
  h _ _ hst

/-- A finite action-deterministic transition system without terminal states,
with initial states and an observation map: the model in which ample sets
are stated. -/
structure AmpleSystem (State Act AP : Type*) [Finite State] [Finite Act] where
  /-- The underlying labelled transition system. -/
  lts : LTS State Act
  /-- The system is action-deterministic. -/
  det : lts.Deterministic
  /-- Initial states. -/
  Init : Set State
  /-- Atomic-proposition labeling. -/
  L : State → Set AP
  /-- No terminal states: every state has an outgoing step. -/
  terminal_free : ∀ s, ∃ a t, lts.Tr s a t

attribute [instance] AmpleSystem.det

/-- The reduced system keeps the same states but only the ample transitions. -/
def AmpleSystem.reduced {State Act AP : Type*} [Finite State] [Finite Act]
    (S : AmpleSystem State Act AP) (ample : State → Set Act) : LTS State Act where
  Tr s a t := S.lts.Tr s a t ∧ a ∈ ample s

/-- Membership in the reduced transition relation. -/
theorem AmpleSystem.reduced_tr {State Act AP : Type*} [Finite State] [Finite Act]
    (S : AmpleSystem State Act AP) (ample : State → Set Act) {s : State} {a : Act}
    {t : State} :
    (S.reduced ample).Tr s a t ↔ S.lts.Tr s a t ∧ a ∈ ample s :=
  Iff.rfl

/-- States reachable from an initial state by reduced steps. -/
def AmpleSystem.ReducedReachable {State Act AP : Type*} [Finite State] [Finite Act]
    (S : AmpleSystem State Act AP) (ample : State → Set Act) (s : State) : Prop :=
  ∃ s₀ ∈ S.Init,
    Relation.ReflTransGen (fun x y => ∃ a, (S.reduced ample).Tr x a y) s₀ s

/-- Initial states are reduced-reachable. -/
theorem AmpleSystem.reducedReachable_initial {State Act AP : Type*} [Finite State]
    [Finite Act] (S : AmpleSystem State Act AP) (ample : State → Set Act) {s : State}
    (h : s ∈ S.Init) : S.ReducedReachable ample s :=
  ⟨s, h, Relation.ReflTransGen.refl⟩

/-- Reduced reachability is closed under reduced steps. -/
theorem AmpleSystem.reducedReachable_step {State Act AP : Type*} [Finite State]
    [Finite Act] (S : AmpleSystem State Act AP) (ample : State → Set Act) {s : State}
    {a : Act} {t : State} (hreach : S.ReducedReachable ample s)
    (hstep : (S.reduced ample).Tr s a t) : S.ReducedReachable ample t := by
  obtain ⟨s₀, hs₀, hpath⟩ := hreach
  exact ⟨s₀, hs₀, hpath.tail ⟨a, hstep⟩⟩

/-- A1 (nonemptiness and enabledness): every reduced-reachable state selects a nonempty
subset of its enabled actions. -/
def AmpleSystem.CondA1 {State Act AP : Type*} [Finite State] [Finite Act]
    (S : AmpleSystem State Act AP) (ample : State → Set Act) : Prop :=
  ∀ s, S.ReducedReachable ample s → (ample s).Nonempty ∧ ample s ⊆ S.lts.outgoingLabels s

/-- A2 (independence of avoiding runs), in the avoiding-prefix reading: a dependent
action can occur in a run from s only at or after a selected action; equivalently a run
avoiding ample(s) uses only actions independent of every selected action. The slides
display A2 with a dependent final action after a prefix; read literally with a strictly
earlier selected action, that display rejects the full selection in the slides' own
semaphore example, so the endpoint-qualified form here is the adopted interpretation,
not a verbatim transcription. Formally, every run of the original system from a
reduced-reachable s whose word avoids ample s uses only actions independent of every
selected action, with ample s held fixed at the starting state. -/
def AmpleSystem.CondA2 {State Act AP : Type*} [Finite State] [Finite Act]
    (S : AmpleSystem State Act AP) (ample : State → Set Act) : Prop :=
  ∀ s, S.ReducedReachable ample s → ∀ (w : List Act) (t : State),
    S.lts.MTr s w t → (∀ a ∈ w, a ∉ ample s) →
      ∀ a ∈ w, ∀ b ∈ ample s, Independent S.lts a b

/-- A3 (stutter selection): at a reduced-reachable state with a partial selection, every
selected action is a stutter action. -/
def AmpleSystem.CondA3 {State Act AP : Type*} [Finite State] [Finite Act]
    (S : AmpleSystem State Act AP) (ample : State → Set Act) : Prop :=
  ∀ s, S.ReducedReachable ample s → ample s ≠ S.lts.outgoingLabels s →
    ∀ a ∈ ample s, IsStutterAction S.lts S.L a

/-- A4 (no ignored actions on reduced cycles): every positive closed walk from a
reduced-reachable state in the reduced system visits a vertex selecting each action
enabled somewhere on the walk. A state `v`
is on the `s`-`w`-`s` walk when some split `w = w₁ ++ w₂` reaches `v` via `w₁` in the
reduced system. -/
def AmpleSystem.CondA4 {State Act AP : Type*} [Finite State] [Finite Act]
    (S : AmpleSystem State Act AP) (ample : State → Set Act) : Prop :=
  ∀ (s : State) (w : List Act), S.ReducedReachable ample s → w ≠ [] →
    (S.reduced ample).MTr s w s → ∀ (a : Act),
    (∃ w₁ w₂ v, w = w₁ ++ w₂ ∧ (S.reduced ample).MTr s w₁ v ∧ S.lts.HasOutLabel v a) →
      ∃ w₁ w₂ v, w = w₁ ++ w₂ ∧ (S.reduced ample).MTr s w₁ v ∧ a ∈ ample v

/-- The four ample-set conditions jointly. -/
def AmpleSystem.AmpleConditions {State Act AP : Type*} [Finite State] [Finite Act]
    (S : AmpleSystem State Act AP) (ample : State → Set Act) : Prop :=
  S.CondA1 ample ∧ S.CondA2 ample ∧ S.CondA3 ample ∧ S.CondA4 ample

/-- The full selection satisfies A1. -/
theorem AmpleSystem.ample_full_A1 {State Act AP : Type*} [Finite State] [Finite Act]
    (S : AmpleSystem State Act AP) :
    S.CondA1 (fun s => S.lts.outgoingLabels s) := by
  intro s _
  refine ⟨?_, Set.Subset.rfl⟩
  obtain ⟨a, t, htr⟩ := S.terminal_free s
  exact ⟨a, ⟨t, htr⟩⟩

/-- Full selections everywhere satisfy A2. -/
theorem AmpleSystem.ample_full_everywhere_A2 {State Act AP : Type*} [Finite State]
    [Finite Act] (S : AmpleSystem State Act AP) (ample : State → Set Act)
    (hfull : ∀ s, ample s = S.lts.outgoingLabels s) :
    S.CondA2 ample := by
  intro s _ w
  cases w with
  | nil =>
    intro _ _ _
    simp
  | cons hd _tl =>
    intro _ hmtr havoid
    rw [MTr.cons_iff] at hmtr
    obtain ⟨s', hhead, _⟩ := hmtr
    have hmem : hd ∈ S.lts.outgoingLabels s := ⟨s', hhead⟩
    have hnot : hd ∉ ample s := havoid hd (by simp)
    rw [hfull s] at hnot
    exact False.elim (hnot hmem)

/-- The full selection satisfies A2: a run avoiding all enabled actions is empty. -/
theorem AmpleSystem.ample_full_A2 {State Act AP : Type*} [Finite State] [Finite Act]
    (S : AmpleSystem State Act AP) :
    S.CondA2 (fun s => S.lts.outgoingLabels s) :=
  S.ample_full_everywhere_A2 (fun s => S.lts.outgoingLabels s) (fun _ => rfl)

/-- The full selection satisfies A3. -/
theorem AmpleSystem.ample_full_A3 {State Act AP : Type*} [Finite State] [Finite Act]
    (S : AmpleSystem State Act AP) :
    S.CondA3 (fun s => S.lts.outgoingLabels s) := by
  intro _ _ hne
  exact False.elim (hne rfl)

/-- Everywhere-full selections satisfy A4. -/
theorem AmpleSystem.ample_full_A4 {State Act AP : Type*} [Finite State] [Finite Act]
    (S : AmpleSystem State Act AP) (ample : State → Set Act)
    (hfull : ∀ s, ample s = S.lts.outgoingLabels s) :
    S.CondA4 ample := by
  intro _ _ _ _ _ _ hex
  obtain ⟨w₁, w₂, v, hw, hmtr, hhas⟩ := hex
  refine ⟨w₁, w₂, v, hw, hmtr, ?_⟩
  rw [hfull v]
  exact hhas

end Cslib.LTS
