/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.ManyToManyStrongPairwiseStability
import Mathlib.Tactic

/-!
# Tests for strong pairwise stability

One worker and one firm, each preferring the other to no partner, a substitutable preference:

* the matching of the two is strongly pairwise stable, so it is pairwise stable and a fixed point;
* the worker and the firm block* the empty matching, so the empty pre-matching is not a fixed
  point.
-/

open Finset MathlibExt.Order MathlibExt.GameTheory.ManyToManyMatching

namespace MathlibExtTest.GameTheory.ManyToManyStrongPairwiseStability

-- Two sets of partners of one agent with the same number of members are equal.
theorem eq_of_card_eq : ∀ A B : Finset Unit, A.card = B.card → A = B := by decide

-- The preference for a partner over none, on the sets of partners of one agent.
def pref : StrictTotalOrder (Finset Unit) :=
  StrictTotalOrder.mk (fun A B => B.card < A.card) (fun A => lt_irrefl A.card)
    (fun h₁ h₂ => lt_trans h₂ h₁) (fun {A B} h => by
      rcases lt_trichotomy A.card B.card with h1 | h1 | h1
      · exact Or.inr h1
      · exact absurd (eq_of_card_eq A B h1) h
      · exact Or.inl h1)

instance : DecidableRel pref.lt := fun A B => inferInstanceAs (Decidable (B.card < A.card))

-- The market of one worker and one firm with that preference.
def market : Market Unit Unit := ⟨fun _ => pref, fun _ => pref⟩

-- Adding the partner to any set gives the set of the partner, so the preference is substitutable.
theorem substitutable : IsSubstitutable pref := by
  intro S S' _ b hb
  have h : ∀ T : Finset Unit, insert b T = {()} := fun T => by
    ext x
    cases x
    cases b
    simp
  rwa [h S, ← h S']

theorem choice_singleton : choice pref {()} = {()} :=
  choice_eq_of_forall_lt pref subset_rfl (by decide)

-- The matching of the worker with the firm.
def full : Matching Unit Unit := ⟨fun _ => {()}, fun _ => {()}, by simp⟩

-- The empty matching.
def empty : Matching Unit Unit := ⟨fun _ => ∅, fun _ => ∅, by simp⟩

-- Nothing blocks* the matching of the two: a pair's set of workers would meet the firm's.
theorem full_isStronglyPairwiseStable : full.IsStronglyPairwiseStable market := by
  refine ⟨⟨fun _ => choice_singleton, fun _ => choice_singleton⟩, fun D f h => ?_⟩
  obtain ⟨w, hw⟩ := h.1
  exact disjoint_left.mp h.2.1 hw (by cases w; exact mem_singleton_self ())

example : full.toPreMatching ∈
    Matching.toPreMatching '' {μ : Matching Unit Unit | μ.IsPairwiseStable market} :=
  (fixPointSet_subset_stronglyPairwiseStable_subset_pairwiseStable market).2
    ⟨full, full_isStronglyPairwiseStable, rfl⟩

example : full.toPreMatching ∈ market.fixPointSet := by
  rw [← stronglyPairwiseStable_eq_fixPointSet market fun _ => substitutable]
  exact ⟨full, full_isStronglyPairwiseStable, rfl⟩

-- The worker and the firm block* a matching in which neither has a partner.
theorem isStrongPairwiseBlock_of_eq_empty {μ : Matching Unit Unit} (hf : ∀ w, μ.firms w = ∅)
    (hw : ∀ f, μ.workers f = ∅) : μ.IsStrongPairwiseBlock market {()} () := by
  refine ⟨singleton_nonempty (), by rw [hw ()]; exact disjoint_empty_right _, ?_, fun v hv => ?_⟩
  · rw [hw (), empty_union]
    exact choice_singleton.symm ▸ subset_rfl
  · rw [mem_singleton.mp hv, hf (), insert_empty]
    exact choice_singleton.symm ▸ mem_singleton_self ()

example : ¬ empty.IsStronglyPairwiseStable market :=
  fun h => h.2 {()} () (isStrongPairwiseBlock_of_eq_empty (fun _ => rfl) fun _ => rfl)

-- The empty pre-matching is not a fixed point: a matching with it as pre-matching is not
-- strongly pairwise stable.
example : empty.toPreMatching ∉ market.fixPointSet := by
  rw [← stronglyPairwiseStable_eq_fixPointSet market fun _ => substitutable]
  rintro ⟨μ, hμ, heq⟩
  exact hμ.2 {()} () (isStrongPairwiseBlock_of_eq_empty
    (fun w => congrArg (fun ν => ν.firms w) heq) fun f => congrArg (fun ν => ν.workers f) heq)

end MathlibExtTest.GameTheory.ManyToManyStrongPairwiseStability
