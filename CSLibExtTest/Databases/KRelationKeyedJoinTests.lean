/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.KRelation
import Mathlib.Data.Fin.VecNotation

/-! # Keyed join support bounds -/

namespace Cslib.Databases.KRelationKeyedJoinTests

open KRelation
open scoped Classical in
example {A D K : Type*} [DecidableEq A] [CommSemiring K] {S T : Finset A}
    (r : KRelation D K S) (s : KRelation D K T)
    (hkey : ∀ x ∈ r.support, ∀ y ∈ r.support, (∀ a ∈ S ∩ T, x.val a = y.val a) → x = y) :
    ((positiveAlgebra A D K).join r s).support.card ≤ s.support.card :=
  card_support_join_le_of_leftKey r s hkey


private abbrev Name := Fin 3
private abbrev ab : Finset Name := {0, 1}
private abbrev bc : Finset Name := {1, 2}
private abbrev Row (S : Finset Name) := Subtype (Tuple.IsOver (D := ℕ) S)

private def row (S : Finset Name) (v : Name → ℕ) : Row S :=
  ⟨fun i => if i ∈ S then some (v i) else none, fun i => by
    by_cases hi : i ∈ S <;> simp [hi]⟩

private abbrev leftRow := row ab ![4, 7, 0]
private abbrev rightOne := row bc ![0, 7, 9]
private abbrev rightTwo := row bc ![0, 7, 10]
private abbrev outputOne := row (ab ∪ bc) ![4, 7, 9]
private abbrev outputTwo := row (ab ∪ bc) ![4, 7, 10]
private abbrev swappedOne := row (bc ∪ ab) ![4, 7, 9]
private abbrev swappedTwo := row (bc ∪ ab) ![4, 7, 10]
private noncomputable abbrev ops := positiveAlgebra Name ℕ ℕ

private noncomputable def leftRelation : KRelation ℕ ℕ ab := Finsupp.single leftRow 2
private noncomputable def rightRelation : KRelation ℕ ℕ bc :=
  Finsupp.single rightOne 3 + Finsupp.single rightTwo 5

private theorem left_support : leftRelation.support = {leftRow} := by
  classical
  ext u
  by_cases h : u = leftRow
  · subst u
    simp [leftRelation]
  · simp [leftRelation, h]

private theorem right_support : rightRelation.support = {rightOne, rightTwo} := by
  classical
  have hne : rightOne ≠ rightTwo := by decide
  ext u
  by_cases h₁ : u = rightOne
  · subst u
    simp [rightRelation, Finsupp.mem_support_iff, Ne.symm hne]
  · by_cases h₂ : u = rightTwo
    · subst u
      simp [rightRelation, Finsupp.mem_support_iff, hne]
    · simp [rightRelation, Finsupp.mem_support_iff,
        h₁, h₂]

private theorem two_le_card {α : Type*} (s : Finset α) {u v : α}
    (hu : u ∈ s) (hv : v ∈ s) (hne : u ≠ v) : 2 ≤ s.card := by
  classical
  have hsub : ({u, v} : Finset α) ⊆ s := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact hu
    · exact hv
  calc
    2 = ({u, v} : Finset α).card := by simp [hne]
    _ ≤ s.card := Finset.card_le_card hsub

private theorem mem_join_nat {S T : Finset Name}
    (r : KRelation ℕ ℕ S) (s : KRelation ℕ ℕ T) (u : Row (S ∪ T))
    (hl : onSubheading Finset.subset_union_left u ∈ r.support)
    (hr : onSubheading Finset.subset_union_right u ∈ s.support) :
    u ∈ (ops.join r s).support := by
  apply Finsupp.mem_support_iff.mpr
  rw [join_apply]
  exact mul_ne_zero (Finsupp.mem_support_iff.mp hl) (Finsupp.mem_support_iff.mp hr)

-- One supported left row keys the join. Both right rows have a match, so the bound is tight.
example : (ops.join leftRelation rightRelation).support.card = 2 ∧
    rightRelation.support.card = 2 := by
  have hs : rightRelation.support.card = 2 := by
    rw [right_support]
    have hne : rightOne ≠ rightTwo := by decide
    simp [hne]
  have hkey : ∀ x ∈ leftRelation.support, ∀ y ∈ leftRelation.support,
      (∀ a ∈ ab ∩ bc, x.val a = y.val a) → x = y := by
    intro x hx y hy _
    rw [left_support] at hx hy
    exact (Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm
  have h₁ : outputOne ∈ (ops.join leftRelation rightRelation).support := by
    apply mem_join_nat
    · rw [show onSubheading Finset.subset_union_left outputOne = leftRow by decide,
        left_support]
      simp
    · rw [show onSubheading Finset.subset_union_right outputOne = rightOne by decide,
        right_support]
      simp
  have h₂ : outputTwo ∈ (ops.join leftRelation rightRelation).support := by
    apply mem_join_nat
    · rw [show onSubheading Finset.subset_union_left outputTwo = leftRow by decide,
        left_support]
      simp
    · rw [show onSubheading Finset.subset_union_right outputTwo = rightTwo by decide,
        right_support]
      simp
  refine ⟨le_antisymm ?_ (two_le_card _ h₁ h₂ (by decide)), hs⟩
  rw [← hs]
  exact card_support_join_le_of_leftKey leftRelation rightRelation hkey

-- Swap the inputs. Two distinct left rows share the key, and one right row matches both.
example : ¬ (ops.join rightRelation leftRelation).support.card ≤
    leftRelation.support.card := by
  have h₁ : swappedOne ∈ (ops.join rightRelation leftRelation).support := by
    apply mem_join_nat
    · rw [show onSubheading Finset.subset_union_left swappedOne = rightOne by decide,
        right_support]
      simp
    · rw [show onSubheading Finset.subset_union_right swappedOne = leftRow by decide,
        left_support]
      simp
  have h₂ : swappedTwo ∈ (ops.join rightRelation leftRelation).support := by
    apply mem_join_nat
    · rw [show onSubheading Finset.subset_union_left swappedTwo = rightTwo by decide,
        right_support]
      simp
    · rw [show onSubheading Finset.subset_union_right swappedTwo = leftRow by decide,
        left_support]
      simp
  have hl := two_le_card _ h₁ h₂ (by decide)
  intro h
  have h' := hl.trans h
  simp [left_support] at h'

end Cslib.Databases.KRelationKeyedJoinTests
