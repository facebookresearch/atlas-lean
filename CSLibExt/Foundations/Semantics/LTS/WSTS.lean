/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Foundations.Semantics.PlaceTransitionNet
public import Mathlib.Order.WellQuasiOrder
public import Mathlib.Order.WellFoundedSet
public import Mathlib.Order.Zorn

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
  has a finite basis.
* `PlaceTransitionNet.toWSTS`: the Petri net's markings under the componentwise
  order, with unlabelled firing steps, form a WSTS.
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

/-- Every upward-closed set in a well-quasi-order has a finite basis: a finite
`B ⊆ U` such that `y ∈ U` exactly when some `b ∈ B` has `b ≤ y`. The empty
set is allowed, with basis `∅`. -/
theorem upward_closed_finite_basis {S : Type*} [Preorder S]
    (hwqo : WellQuasiOrdered ((· ≤ ·) : S → S → Prop)) {U : Set S}
    (hU : IsUpperSet U) :
    ∃ B : Set S, B.Finite ∧ B ⊆ U ∧ ∀ y, (y ∈ U ↔ ∃ b ∈ B, b ≤ y) := by
  let : WellQuasiOrderedLE S := ⟨hwqo⟩
  have hmin : ∀ y ∈ U, ∃ m, Minimal (· ∈ U) m ∧ m ≤ y := by
    intro y hy
    obtain ⟨m, hmy, hm⟩ := (Set.isPWO_of_wellQuasiOrderedLE U).exists_le_minimal hy
    exact ⟨m, hm, hmy⟩
  have hchain : ∀ c ⊆ {D : Set S | (∀ x ∈ D, Minimal (· ∈ U) x) ∧
      IsAntichain (· ≤ ·) D}, IsChain (· ⊆ ·) c →
      ∃ ub ∈ {D : Set S | (∀ x ∈ D, Minimal (· ∈ U) x) ∧ IsAntichain (· ≤ ·) D},
        ∀ s ∈ c, s ⊆ ub := by
    intro c hcS hchain
    refine ⟨⋃₀ c, ?_, fun s hs => Set.subset_sUnion_of_mem hs⟩
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨s, hs, hxs⟩ := Set.mem_sUnion.mp hx
      obtain ⟨hsmin, -⟩ := hcS hs
      exact hsmin x hxs
    · intro a ha b hb hne
      obtain ⟨s₁, hs₁, ha₁⟩ := Set.mem_sUnion.mp ha
      obtain ⟨s₂, hs₂, hb₂⟩ := Set.mem_sUnion.mp hb
      obtain ⟨-, hsanti₁⟩ := hcS hs₁
      obtain ⟨-, hsanti₂⟩ := hcS hs₂
      rcases eq_or_ne s₁ s₂ with rfl | hne12
      · exact hsanti₂ ha₁ hb₂ hne
      · rcases hchain hs₁ hs₂ hne12 with h | h
        · exact hsanti₂ (h ha₁) hb₂ hne
        · exact hsanti₁ ha₁ (h hb₂) hne
  obtain ⟨B, hBmax⟩ := zorn_subset _ hchain
  obtain ⟨hBmin, hBanti⟩ := hBmax.prop
  have hBfin : B.Finite := hBanti.finite_of_wellQuasiOrdered hwqo
  have hBU : B ⊆ U := fun b hb => (hBmin b hb).prop
  have hcov : ∀ y ∈ U, ∃ b ∈ B, b ≤ y := by
    intro y hy
    obtain ⟨m, hm, hmy⟩ := hmin y hy
    by_contra hnone
    have hnone' : ∀ b ∈ B, ¬ b ≤ y := fun b hb hle => hnone ⟨b, hb, hle⟩
    have hmB : m ∉ B := fun h => hnone ⟨m, h, hmy⟩
    have hins : insert m B ∈
        {D : Set S | (∀ x ∈ D, Minimal (· ∈ U) x) ∧ IsAntichain (· ≤ ·) D} := by
      refine ⟨?_, ?_⟩
      · intro x hx
        rw [Set.mem_insert_iff] at hx
        rcases hx with rfl | hxB
        · exact hm
        · exact hBmin x hxB
      · intro a ha b hb hne
        rw [Set.mem_insert_iff] at ha hb
        rcases ha with rfl | haB <;> rcases hb with rfl | hbB
        · exact absurd rfl hne
        · exact fun hmb =>
            hnone ⟨b, hbB, ((hBmin b hbB).le_of_le hm.prop hmb).trans hmy⟩
        · exact fun ham => hnone ⟨a, haB, ham.trans hmy⟩
        · exact hBanti haB hbB hne
    have hsub : insert m B ⊆ B := hBmax.le_of_ge hins (Set.subset_insert m B)
    exact hmB (hsub (Set.mem_insert m B))
  refine ⟨B, hBfin, hBU, fun y => ⟨?_, ?_⟩⟩
  · exact fun hy => hcov y hy
  · rintro ⟨b, hbB, hble⟩
    exact hU hble (hBU hbB)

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

/-- Every upward-closed set of markings has a finite basis. -/
theorem marking_finite_basis {P T : Type*} [Fintype P] [Fintype T]
    (N : PlaceTransitionNet P T) {U : Set (Marking P)} (hU : IsUpperSet U) :
    ∃ B : Set (Marking P), B.Finite ∧ B ⊆ U ∧ ∀ y, (y ∈ U ↔ ∃ b ∈ B, b ≤ y) :=
  upward_closed_finite_basis N.toWSTS.wqo hU

end PlaceTransitionNet

end Cslib
