/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Foundations.Semantics.LTS.WSTS
import Mathlib.Data.Fintype.Fin

/-!
# Tests for well-structured transition systems and Petri-net instances

Small nets exercise enabling, firing, monotonicity of firing in the old
marking, strong compatibility of the unlabelled firing relation, and the
finite-basis theorem for upward-closed sets of markings.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.LTS.WSTSTests

/-- One place, one transition: consumes 2 tokens, produces 3. -/
def loopNet : PlaceTransitionNet (Fin 1) (Fin 1) where
  nonempty := ⟨.inl 0⟩
  input _ _ := 2
  output _ _ := 3

theorem loop_enabled : loopNet.Enabled (fun _ => 2) 0 := by decide

/-- Producing does not enable: the old marking alone must cover the input. -/
theorem loop_not_enabled : ¬ loopNet.Enabled (fun _ => 1) 0 := by decide

theorem loop_fire : loopNet.toLTS.Tr (fun _ => 2) 0 (fun _ => 3) :=
  ⟨loop_enabled, fun _ => rfl⟩

theorem loop_mono :
    ∃ M1', loopNet.toLTS.Tr (fun _ => 5) 0 M1' ∧
      (fun _ => 3) ≤ M1' ∧ M1' 0 = 6 := by
  have hMM : (fun _ : Fin 1 => (2 : ℕ)) ≤ (fun _ => 5) := by
    intro _
    change (2 : ℕ) ≤ 5
    decide
  obtain ⟨M1', hTr, hle⟩ := loopNet.toLTS_Tr_mono hMM loop_fire
  exact ⟨M1', hTr, hle, hTr.2 0⟩

/-- Two places, one transition: takes 2 from place 0, puts 1 at place 1. -/
def moveNet : PlaceTransitionNet (Fin 2) (Fin 1) where
  nonempty := ⟨.inl 0⟩
  input p _ := if p = 0 then 2 else 0
  output _ p := if p = 1 then 1 else 0

abbrev m20 : PlaceTransitionNet.Marking (Fin 2) :=
  fun p => if p = 0 then 2 else 0

abbrev m01 : PlaceTransitionNet.Marking (Fin 2) :=
  fun p => if p = 0 then 0 else 1

abbrev m74 : PlaceTransitionNet.Marking (Fin 2) :=
  fun p => if p = 0 then 7 else 4

abbrev m19 : PlaceTransitionNet.Marking (Fin 2) :=
  fun p => if p = 0 then 1 else 9

abbrev m30 : PlaceTransitionNet.Marking (Fin 2) :=
  fun p => if p = 0 then 3 else 0

theorem move_fire : moveNet.toLTS.Tr m20 0 m01 := by
  refine ⟨by decide, by decide⟩

/-- Tokens at place 1 do not compensate for the shortage at place 0. -/
theorem move_not_enabled : ¬ moveNet.Enabled m19 0 := by decide

theorem move_le : m20 ≤ m74 := Fin.forall_fin_two.mpr ⟨by decide, by decide⟩

theorem enabled_mono : moveNet.Enabled m20 0 → moveNet.Enabled m74 0 :=
  fun h => PlaceTransitionNet.Enabled.mono moveNet move_le h

example : moveNet.Enabled m74 0 := enabled_mono move_fire.1

theorem move_mono : ∃ M1', moveNet.toLTS.Tr m74 0 M1' ∧ m01 ≤ M1' :=
  moveNet.toLTS_Tr_mono move_le move_fire

/-- No places: one transition, zero weights. -/
def emptyPlaces : PlaceTransitionNet (Fin 0) (Fin 1) where
  nonempty := ⟨.inr 0⟩
  input := Fin.elim0
  output _ := Fin.elim0

example : WSTS (PlaceTransitionNet.Marking (Fin 0)) := emptyPlaces.toWSTS

theorem marking_unique (M M' : PlaceTransitionNet.Marking (Fin 0)) : M = M' :=
  funext fun p => p.elim0

theorem empty_places_step (M : PlaceTransitionNet.Marking (Fin 0)) :
    emptyPlaces.toWSTS.step M M :=
  ⟨0, ⟨fun p => p.elim0, fun p => p.elim0⟩⟩

/-- No transitions: two places, no arcs. -/
def noTransitions : PlaceTransitionNet (Fin 2) (Fin 0) where
  nonempty := ⟨.inl 0⟩
  input _ := Fin.elim0
  output := Fin.elim0

example : WSTS (PlaceTransitionNet.Marking (Fin 2)) := noTransitions.toWSTS

theorem no_steps (M M' : PlaceTransitionNet.Marking (Fin 2)) :
    ¬ noTransitions.toWSTS.step M M' := by
  rintro ⟨t, _⟩
  exact t.elim0

/-- Markings with at least 3 tokens at place 0. -/
abbrev U : Set (PlaceTransitionNet.Marking (Fin 2)) := {M | 3 ≤ M 0}

theorem isUpperSet_U : IsUpperSet U := by
  intro x y hle hx
  exact le_trans hx (hle 0)

theorem mem_above (M : PlaceTransitionNet.Marking (Fin 2)) (hM : M ∈ U) :
    m30 ≤ M := by
  change ∀ p, m30 p ≤ M p
  rw [Fin.forall_fin_two]
  constructor
  · change (3 : ℕ) ≤ M 0
    exact hM
  · change (0 : ℕ) ≤ M 1
    exact Nat.zero_le _

theorem singleton_basis :
    ∀ y : PlaceTransitionNet.Marking (Fin 2),
      (y ∈ U ↔ ∃ b ∈ ({m30} : Set _), b ≤ y) := by
  intro y
  constructor
  · intro hy
    exact ⟨m30, rfl, mem_above y hy⟩
  · rintro ⟨b, hb, hle⟩
    have hb' : b = m30 := hb
    subst hb'
    exact hle 0

theorem mem_basis_of_char (B : Set (PlaceTransitionNet.Marking (Fin 2)))
    (hBU : B ⊆ U)
    (hchar : ∀ y : PlaceTransitionNet.Marking (Fin 2),
      (y ∈ U ↔ ∃ b ∈ B, b ≤ y)) : m30 ∈ B := by
  have hm30 : m30 ∈ U := by
    change (3 : ℕ) ≤ m30 0
    decide
  obtain ⟨b, hbB, hle⟩ := (hchar m30).mp hm30
  have habove := mem_above b (hBU hbB)
  have heq : b = m30 := le_antisymm hle habove
  rwa [heq] at hbB

theorem finite_basis_pinned :
    ∃ B : Set (PlaceTransitionNet.Marking (Fin 2)),
      B.Finite ∧ B ⊆ U ∧
        (∀ y : PlaceTransitionNet.Marking (Fin 2),
          (y ∈ U ↔ ∃ b ∈ B, b ≤ y)) ∧ m30 ∈ B := by
  obtain ⟨B, hfin, hsub, hchar⟩ := moveNet.marking_finite_basis isUpperSet_U
  exact ⟨B, hfin, hsub, hchar, mem_basis_of_char B hsub hchar⟩

theorem strong_compat_witness :
    ∃ t' lbl', moveNet.toLTS.Tr m74 lbl' t' ∧ lbl' = 0 ∧
      m01 ≤ t' ∧ t' 0 = 5 ∧ t' 1 = 5 := by
  obtain ⟨t', hstep, hle⟩ :=
    moveNet.toLTS_unlabelledTr_stronglyCompatible move_le ⟨0, move_fire⟩
  obtain ⟨lbl, hTr⟩ := hstep
  have hlbl : lbl = 0 := Subsingleton.elim lbl 0
  refine ⟨t', lbl, hTr, hlbl, hle, ?_, ?_⟩
  · have h := hTr.2 0
    rw [hlbl] at h
    exact h
  · have h := hTr.2 1
    rw [hlbl] at h
    exact h

theorem wsts_compat_agrees :
    ∃ t', Relation.ReflTransGen moveNet.toWSTS.step m74 t' ∧ m01 ≤ t' :=
  moveNet.toWSTS.compat move_le ⟨0, move_fire⟩

/-- Covering with no steps: `m20` is below `m30`, so the empty run covers. -/
theorem cancover_zero_steps :
    WSTS.CanCover noTransitions.toWSTS.step m30 m20 := by
  have hle : m20 ≤ m30 := Fin.forall_fin_two.mpr ⟨by decide, by decide⟩
  exact ⟨m30, Relation.ReflTransGen.refl, hle⟩

/-- No run from `m20` covers `m30`: `m20` is the only reachable marking. -/
theorem not_cancover_zero_steps :
    ¬ WSTS.CanCover noTransitions.toWSTS.step m20 m30 := by
  rintro ⟨t', hrun, hle⟩
  have hfix : t' = m20 := by
    induction hrun with
    | refl => rfl
    | tail _ hstep _ => exact (no_steps _ _ hstep).elim
  subst hfix
  exact absurd hle (by decide)

/-- The one-place loop net is finitely branching: successors are unique. -/
theorem finitely_branching :
    WSTS.FinitelyBranching loopNet.toWSTS.step := by
  intro s
  apply Set.Subsingleton.finite
  intro t1 ht1 t2 ht2
  obtain ⟨l1, hTr1⟩ := ht1
  obtain ⟨l2, hTr2⟩ := ht2
  have hlbl : l1 = l2 := Subsingleton.elim l1 l2
  subst hlbl
  exact funext fun p => (hTr1.2 p).trans (hTr2.2 p).symm

#print axioms loop_enabled

#print axioms loop_not_enabled

#print axioms loop_fire

#print axioms loop_mono

#print axioms move_fire

#print axioms move_not_enabled

#print axioms move_le

#print axioms enabled_mono

#print axioms move_mono

#print axioms marking_unique

#print axioms empty_places_step

#print axioms no_steps

#print axioms isUpperSet_U

#print axioms mem_above

#print axioms singleton_basis

#print axioms mem_basis_of_char

#print axioms finite_basis_pinned

#print axioms strong_compat_witness

#print axioms wsts_compat_agrees

#print axioms cancover_zero_steps

#print axioms not_cancover_zero_steps

#print axioms finitely_branching

end Cslib.LTS.WSTSTests
