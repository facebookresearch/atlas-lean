/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.MinimalClosedFamilies
import Mathlib.Topology.NoetherianSpace
import Mathlib.Tactic

/-! # Tests separating minimal from least, and hereditary Lindelöfness from second countability -/

open Set Filter Topology TopologicalSpace ClosedFamilyReduction

namespace MinimalClosedFamiliesTest

-- The reduction principle holds on an uncountable cofinite space even though no point
-- has a countable local base. This is not an application of second-countable reduction.
example (D : Type*) [Uncountable D] :
    (∀ F : Set (Set (CofiniteTopology D)), F.Nonempty → (∀ S ∈ F, IsClosed S) →
      (∀ C : ℕ → Set (CofiniteTopology D), Antitone C → (∀ n, C n ∈ F) → ⋂ n, C n ∈ F) →
      ∃ M, Minimal (· ∈ F) M) ∧ ∀ x : CofiniteTopology D, ¬ (𝓝 x).IsCountablyGenerated := by
  have hl : HereditarilyLindelofSpace (CofiniteTopology D) :=
    ⟨fun S _ => (NoetherianSpace.isCompact S).isLindelof⟩
  refine ⟨hereditary_iff.mp hl, ?_⟩
  intro x h
  have co : cofinite ≤ 𝓝 x := CofiniteTopology.nhds_eq x ▸ le_sup_right
  have small : ({x}ᶜ : Set (CofiniteTopology D)).Countable := by
    simpa only [ker_nhds] using countable_compl_ker co
  have all : (univ : Set (CofiniteTopology D)).Countable := by
    simpa using (countable_singleton x).union small
  have := countable_univ_iff.mp all
  exact not_countable ((CofiniteTopology.of : D ≃ CofiniteTopology D).injective.countable)

-- Two singleton closed sets are both minimal, with no least member, even though every
-- decreasing sequence in the family is constant and its intersection belongs to the family.
example : let F := range (fun b : Bool => ({b} : Set Bool))
    (∀ C : ℕ → Set Bool, Antitone C → (∀ n, C n ∈ F) → ⋂ n, C n ∈ F) ∧
      (∀ S ∈ F, Minimal (· ∈ F) S) ∧ ¬ ∃ S ∈ F, ∀ B ∈ F, S ⊆ B := by
  intro F
  have min : ∀ S ∈ F, Minimal (· ∈ F) S := by
    rintro _ ⟨b, rfl⟩
    refine ⟨mem_range_self b, ?_⟩; rintro _ ⟨c, rfl⟩ h
    have e : c = b := h (mem_singleton c); subst c; exact Subset.rfl
  refine ⟨?_, min, ?_⟩
  · intro C h hC
    have eq (n : ℕ) : C n = C 0 := (min _ (hC 0)).eq_of_le (hC n) (h n.zero_le)
    simpa only [eq, iInter_const] using hC 0
  · rintro ⟨_, ⟨b, rfl⟩, h⟩
    have e : b = !b := h _ (mem_range_self (!b)) (mem_singleton b)
    cases b <;> contradiction

-- In the compact Hausdorff counterexample, infinity is in *every* remainder, but the
-- singleton consisting of infinity is not a member. Thus arbitrary intersections differ
-- from the countable intersections promised in the theorem.
open OnePoint in
example (D : Type*) [TopologicalSpace D] [DiscreteTopology D] [Uncountable D] :
    let F := remainders (fun d : D => ({(d : OnePoint D)} : Set (OnePoint D)))
    ⋂₀ F = {∞} ∧ ({∞} : Set (OnePoint D)) ∉ F := by
  intro F
  have hinf : ∀ S ∈ F, (∞ : OnePoint D) ∈ S := by
    rintro _ ⟨J, _, rfl⟩; simp
  constructor
  · ext x; induction x using OnePoint.rec with
    | infty => exact iff_of_true (mem_sInter.mpr (hinf · ·)) rfl
    | coe d =>
      have h : ({(d : OnePoint D)}ᶜ : Set (OnePoint D)) ∈ F :=
        ⟨{d}, countable_singleton _, by simp⟩
      have out : (d : OnePoint D) ∉ ⋂₀ F := fun hd => (mem_sInter.mp hd _ h) rfl
      simp [out]
  · intro h
    have hm : Minimal (· ∈ F) ({∞} : Set (OnePoint D)) :=
      ⟨h, fun _ hS _ => singleton_subset_iff.mpr (hinf _ hS)⟩
    exact (compact_counterfamily D).2.2.2.2.2 ⟨_, hm⟩

end MinimalClosedFamiliesTest
