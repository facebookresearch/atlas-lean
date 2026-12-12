/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.Matching.ManyToMany
import Mathlib.Tactic

/-!
# Tests for many-to-many matching

One worker and one firm who each prefer the other to nobody. The empty matching has the pairwise
block of the two, so it is not pairwise stable; the matching of the two is individually rational
and pairwise stable, and as a pre-matching it is a fixed point of the operator `T`, hence, by the
theorem, an individually rational matching.
-/

namespace MathlibExt.GameTheory.ManyToManyMatchingTests

open Finset MathlibExt.Order MathlibExt.GameTheory.ManyToManyMatching

/-- The strict total order of an injective rank function, smaller ranks first. -/
def ofRank {α : Type*} (r : α → ℕ) (hr : Function.Injective r) : StrictTotalOrder α where
  lt a b := r a < r b
  irrefl _ := lt_irrefl _
  trans h1 h2 := h1.trans h2
  total {a b} hab := by
    rcases lt_trichotomy (r a) (r b) with h | h | h
    · exact Or.inl h
    · exact absurd (hr h) hab
    · exact Or.inr h

/-- The rank of a set of partners among `Fin 1`: the full set first, then the empty set. -/
def rankOne : Finset (Fin 1) → ℕ := fun A => if A = {0} then 0 else 1

theorem rankOne_injective : Function.Injective rankOne := by decide

/-- The preference of an agent who prefers its one possible partner to nobody. -/
def wantsPartner : StrictTotalOrder (Finset (Fin 1)) := ofRank rankOne rankOne_injective

/-- One worker and one firm, each preferring the other to nobody. -/
def market : Market (Fin 1) (Fin 1) := ⟨fun _ => wantsPartner, fun _ => wantsPartner⟩

theorem choice_singleton : choice wantsPartner {0} = {0} := by
  apply choice_eq_of_forall_lt wantsPartner subset_rfl
  intro T hT hne
  have hT0 : T = ∅ := by
    rcases subset_singleton_iff.mp hT with h | h
    · exact h
    · exact absurd h hne
  subst hT0
  change rankOne {0} < rankOne ∅
  decide

/-- The empty matching. -/
def emptyMatching : Matching (Fin 1) (Fin 1) := ⟨fun _ => ∅, fun _ => ∅, by simp⟩

/-- The matching of the worker and the firm. -/
def fullMatching : Matching (Fin 1) (Fin 1) := ⟨fun _ => {0}, fun _ => {0}, by decide⟩

/-- The worker and the firm block the empty matching. -/
example : emptyMatching.IsPairwiseBlock market 0 0 := by
  refine ⟨by simp [emptyMatching], ?_, ?_⟩ <;>
    simp [emptyMatching, market, choice_singleton]

/-- So the empty matching is not pairwise stable. -/
example : ¬ emptyMatching.IsPairwiseStable market := fun h =>
  h.2 0 0 ⟨by simp [emptyMatching], by simp [emptyMatching, market, choice_singleton],
    by simp [emptyMatching, market, choice_singleton]⟩

theorem fullMatching_isIndividuallyRational : fullMatching.IsIndividuallyRational market :=
  ⟨fun _ => choice_singleton, fun _ => choice_singleton⟩

/-- The matching of the two is pairwise stable. -/
example : fullMatching.IsPairwiseStable market := by
  refine ⟨fullMatching_isIndividuallyRational, fun w f h => h.1 ?_⟩
  fin_cases w
  simp [fullMatching]

/-- As a pre-matching, the matching of the two is a fixed point of `T`. -/
theorem fullMatching_mem_fixPointSet : fullMatching.toPreMatching ∈ market.fixPointSet := by
  have hU : ∀ f, market.willingWorkers fullMatching.toPreMatching f = {0} := by
    intro f
    ext w
    fin_cases w; fin_cases f
    simp [Market.willingWorkers, fullMatching, Matching.toPreMatching, market, choice_singleton]
  have hV : ∀ w, market.willingFirms fullMatching.toPreMatching w = {0} := by
    intro w
    ext f
    fin_cases w; fin_cases f
    simp [Market.willingFirms, fullMatching, Matching.toPreMatching, market, choice_singleton]
  change market.operator fullMatching.toPreMatching = fullMatching.toPreMatching
  unfold Market.operator
  simp only [hU, hV]
  simp [market, choice_singleton, fullMatching, Matching.toPreMatching]

/-- Hence, by the theorem, a fixed point gives an individually rational matching. -/
example : ∃ μ : Matching (Fin 1) (Fin 1), μ.toPreMatching = fullMatching.toPreMatching ∧
    μ.IsIndividuallyRational market :=
  market.exists_matching_of_mem_fixPointSet fullMatching_mem_fixPointSet

end MathlibExt.GameTheory.ManyToManyMatchingTests
