/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Foundations.Semantics.PlaceTransitionNet
public import Mathlib.Order.WellQuasiOrder
public import MathlibExt.Order.FiniteBasis

/-!
# Well-structured transition systems

A well-structured transition system (WSTS) is a transition system whose states
carry a well-quasi-order that is upward compatible with the steps: whenever
`s ≤ t` and `s` steps to `s'`, the state `t` reaches in zero or more steps
some `t'` with `s' ≤ t'`. The order is a genuine preorder; no antisymmetry
is assumed anywhere.

## Main definitions and statements

* `WSTS`: a transition system with a well-quasi-order and upward compatibility.
* `WSTS.StronglyCompatible`: upward compatibility with a single matching step.
* `WSTS.StronglyCompatible.compat`: strong compatibility implies compatibility.
* `WSTS.CanCover`: a target is coverable when some reachable state is above it.
* `WSTS.FinitelyBranching`: every state has finitely many successors. This is a
  separate notion and is *not* part of the `WSTS` definition.
* `upward_closed_finite_basis`: every upward-closed set in a well-quasi-order
  has a finite basis (imported from MathlibExt).
* `PlaceTransitionNet.toWSTS`: the Petri net's markings under the componentwise
  order, with unlabelled firing steps, form a WSTS. The net has finitely many
  places and transitions (the `[Fintype P]` and `[Fintype T]` instances), and
  finiteness of the place set is what makes the componentwise marking order a
  well-quasi-order (Dickson).
* `PlaceTransitionNet.Enabled.mono`, `PlaceTransitionNet.toLTS_Tr_mono`:
  enabling and firing are monotone in the old marking.
* `PlaceTransitionNet.marking_finite_basis`: every upward-closed set of
  markings has a finite basis.

## Non-goals

Coverability decidability and the backward coverability algorithm are a
separate leaf and are not developed here.

## References

* A. Finkel and Ph. Schnoebelen, “Well-structured transition systems
  everywhere!”, *Theoretical Computer Science* 256(1–2), 2001, pp. 63–92.

The definitions here are the standard ones for well-structured transition systems.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib

/-- A well-structured transition system: states in a preorder `S`, a step
relation, a well-quasi-order (every infinite sequence `σ` has `i < j` with
`σ i ≤ σ j`), and upward compatibility: if `s ≤ t` and `s` steps to `s'`,
then `t` reaches in zero or more steps some `t'` with `s' ≤ t'`. -/
structure WSTS (S : Type*) [Preorder S] where
  /-- The one-step transition relation. -/
  step : S → S → Prop
  /-- The state order is a well-quasi-order. -/
  wqo : WellQuasiOrdered ((· ≤ ·) : S → S → Prop)
  /-- Upward compatibility of steps with the order. -/
  compat : ∀ {s t s'}, s ≤ t → step s s' →
    ∃ t', Relation.ReflTransGen step t t' ∧ s' ≤ t'

namespace WSTS

/-- Strong upward compatibility: the matching run is a single step. -/
def StronglyCompatible {S : Type*} [Preorder S] (step : S → S → Prop) : Prop :=
  ∀ {s t s'}, s ≤ t → step s s' → ∃ t', step t t' ∧ s' ≤ t'

/-- A single matching step is a `ReflTransGen` run, so strong compatibility
implies compatibility. -/
theorem StronglyCompatible.compat {S : Type*} [Preorder S]
    {step : S → S → Prop} (h : StronglyCompatible step) {s t s'}
    (hle : s ≤ t) (hs : step s s') :
    ∃ t', Relation.ReflTransGen step t t' ∧ s' ≤ t' := by
  obtain ⟨t', ht, hle'⟩ := h hle hs
  exact ⟨t', Relation.ReflTransGen.single ht, hle'⟩

/-- Covering: `t` can be covered from `s` when some state reachable from `s`
is above `t`. -/
def CanCover {S : Type*} [Preorder S] (step : S → S → Prop) (s t : S) : Prop :=
  ∃ t', Relation.ReflTransGen step s t' ∧ t ≤ t'

/-- Finite branching: every state has a finite successor set. -/
def FinitelyBranching {S : Type*} (step : S → S → Prop) : Prop :=
  ∀ s, {t | step s t}.Finite

end WSTS

namespace PlaceTransitionNet

/-- Enabling is monotone in the marking: a transition enabled at `M` stays
enabled at any marking above `M`. -/
theorem Enabled.mono {P T : Type*} [Fintype P] [Fintype T]
    (N : PlaceTransitionNet P T) {M M' : Marking P} (hMM : M ≤ M') {t : T}
    (h : N.Enabled M t) : N.Enabled M' t :=
  fun p => (h p).trans (hMM p)

/-- Firing is monotone in the old marking: firing the same transition from a
larger marking reaches a larger marking. -/
theorem toLTS_Tr_mono {P T : Type*} [Fintype P] [Fintype T]
    (N : PlaceTransitionNet P T) {M M' : Marking P} (hMM : M ≤ M') {t : T}
    {M1 : Marking P} (h : N.toLTS.Tr M t M1) :
    ∃ M1', N.toLTS.Tr M' t M1' ∧ M1 ≤ M1' := by
  refine ⟨fun p => M' p - N.input p t + N.output t p, ⟨?_, ?_⟩, ?_⟩
  · exact Enabled.mono N hMM h.1
  · exact fun p => rfl
  · intro p
    rw [h.2 p]
    exact Nat.add_le_add_right (Nat.sub_le_sub_right (hMM p) _) _

/-- The unlabelled firing relation is strongly compatible with the
componentwise order on markings. -/
theorem toLTS_unlabelledTr_stronglyCompatible {P T : Type*} [Fintype P]
    [Fintype T] (N : PlaceTransitionNet P T) :
    WSTS.StronglyCompatible N.toLTS.UnlabelledTr := by
  intro s t s' hle hstep
  obtain ⟨lbl, hTr⟩ := hstep
  obtain ⟨M1', hTr', hle'⟩ := N.toLTS_Tr_mono hle hTr
  exact ⟨M1', ⟨lbl, hTr'⟩, hle'⟩

/-- The WSTS of a net: markings with the componentwise order and the
unlabelled firing steps. -/
def toWSTS {P T : Type*} [Fintype P] [Fintype T]
    (N : PlaceTransitionNet P T) : WSTS (Marking P) where
  step := N.toLTS.UnlabelledTr
  wqo := wellQuasiOrdered_le
  compat :=
    WSTS.StronglyCompatible.compat N.toLTS_unlabelledTr_stronglyCompatible

/-- Every upward-closed set of markings has a finite basis. The net has
finitely many places and transitions (the `[Fintype P]` and `[Fintype T]`
instances), and finiteness of the place set is what makes the componentwise
order on markings a well-quasi-order (Dickson). -/
theorem marking_finite_basis {P T : Type*} [Fintype P] [Fintype T]
    (N : PlaceTransitionNet P T) {U : Set (Marking P)} (hU : IsUpperSet U) :
    ∃ B : Set (Marking P), B.Finite ∧ B ⊆ U ∧ ∀ y, (y ∈ U ↔ ∃ b ∈ B, b ≤ y) :=
  upward_closed_finite_basis N.toWSTS.wqo hU

end PlaceTransitionNet

end Cslib
