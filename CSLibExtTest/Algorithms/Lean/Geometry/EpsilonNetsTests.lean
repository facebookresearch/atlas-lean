/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.EpsilonNets
import Mathlib.Tactic.NormNum

/-!
# Range-space sampling tests

The reference set has four points; the only range contains two of them. The tests count the
reference and multiset intersections independently, then use the public characterizations to
check hit and approximation thresholds, including equality and empty or unsupported inputs.
Full power sets check shattering and both finite and unbounded VC dimension.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Geometry

open Set Cslib.MachineLearning.PACLearning

private def points : Finset ℕ := {0, 1, 2, 3}

private def pair : Set ℕ := {0, 1}

private def oneRange (r : Set ℕ) : Hypergraph ℕ where
  vertexSet := points
  edgeSet := {r ∩ points}
  subset_vertexSet_of_mem_edgeSet' := by
    intro t ht
    rw [Set.mem_singleton_iff.mp ht]
    exact Set.inter_subset_right

private theorem pair_subset_points : pair ⊆ (points : Set ℕ) := by
  intro a ha
  simp only [pair, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  rcases ha with rfl | rfl <;> decide

private theorem oneRange_pair : (oneRange pair).edgeSet = {pair} := by
  simp [oneRange, Set.inter_eq_left.mpr pair_subset_points]

private theorem pair_mem_ranges : pair ∈ (oneRange pair).edgeSet := by
  rw [oneRange_pair]
  simp

private theorem mass_pair : Hypergraph.rangeMass points pair = 1 / 2 := by
  classical
  have hfilter : points.filter (· ∈ pair) = {0, 1} := by
    ext a
    simp [points, pair]
    tauto
  have hits : ({0, 1} : Finset ℕ).card = 2 := by decide
  have total : points.card = 4 := by decide
  rw [Hypergraph.rangeMass_eq_card_filter, hfilter, hits, total]
  norm_num

example : Hypergraph.rangeMass (∅ : Finset ℕ) pair = 0 := by
  classical
  simp [Hypergraph.rangeMass_eq_card_filter]

-- Numerator and denominator are evaluated separately; duplicates contribute to both counts.
private def repeated : Multiset ℕ := 0 ::ₘ 0 ::ₘ 0 ::ₘ 2 ::ₘ 0

private theorem repeated_card : repeated.card = 4 := by decide

open scoped Classical in
private theorem repeated_hits : (repeated.filter (· ∈ pair)).card = 3 := by
  simp [repeated, pair]

example : (oneRange pair).IsEpsilonNet points (1 / 2) ({0} : Multiset ℕ) := by
  apply (Hypergraph.isEpsilonNet_iff _ _ _ _).2
  refine ⟨by decide, Set.Subset.rfl, by norm_num [Set.mem_Icc], ?_, ?_⟩
  · intro a ha
    have ha' : a = 0 := Multiset.mem_singleton.mp ha
    subst a
    decide
  · intro r hr _
    rw [oneRange_pair] at hr
    have hr' : r = pair := Set.mem_singleton_iff.mp hr
    subst r
    exact Set.not_disjoint_iff.mpr ⟨0, by simp, by simp [pair]⟩

example : ¬ (oneRange pair).IsEpsilonNet points (1 / 2) ({2} : Multiset ℕ) := by
  rw [Hypergraph.isEpsilonNet_iff]
  rintro ⟨_, _, _, _, h⟩
  apply h pair pair_mem_ranges (by rw [mass_pair])
  apply Set.disjoint_left.mpr
  intro a ha hap
  have ha' : a = 2 := Multiset.mem_singleton.mp ha
  subst a
  simp [pair] at hap

example : (oneRange pair).IsEpsilonNet points 1 0 := by
  apply (Hypergraph.isEpsilonNet_iff _ _ _ _).2
  refine ⟨by decide, Set.Subset.rfl, by norm_num [Set.mem_Icc], by simp, ?_⟩
  intro r hr hlarge
  rw [oneRange_pair] at hr
  have hr' : r = pair := Set.mem_singleton_iff.mp hr
  subst r
  rw [mass_pair] at hlarge
  norm_num at hlarge

example (N : Multiset ℕ) : ¬ (oneRange ∅).IsEpsilonNet points 0 N := by
  classical
  rw [Hypergraph.isEpsilonNet_iff]
  rintro ⟨_, _, _, _, h⟩
  have hr : (∅ : Set ℕ) ∈ (oneRange ∅).edgeSet := by simp [oneRange]
  exact h ∅ hr (by simp [Hypergraph.rangeMass_eq_card_filter]) (by simp)

example : ¬ (oneRange pair).IsEpsilonNet points 1 ({4} : Multiset ℕ) := by
  rw [Hypergraph.isEpsilonNet_iff]
  rintro ⟨_, _, _, hs, _⟩
  have h4 : 4 ∈ points := hs 4 (by simp)
  exact (by decide : 4 ∉ points) h4

example : (oneRange pair).IsEpsilonSample points (1 / 4) repeated := by
  apply (Hypergraph.isEpsilonSample_iff _ _ _ _).2
  refine ⟨by decide, Set.Subset.rfl, by norm_num [Set.mem_Icc], by decide, ?_, ?_⟩
  · intro a ha
    simp only [repeated, Multiset.mem_cons, Multiset.notMem_zero, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> decide
  · intro r hr
    rw [oneRange_pair] at hr
    have hr' : r = pair := Set.mem_singleton_iff.mp hr
    subst r
    rw [mass_pair, repeated_hits, repeated_card]
    norm_num [Set.mem_Icc]

example : ¬ (oneRange pair).IsEpsilonSample points (1 / 8) repeated := by
  rw [Hypergraph.isEpsilonSample_iff]
  rintro ⟨_, _, _, _, _, h⟩
  have hpair := h pair pair_mem_ranges
  rw [mass_pair, repeated_hits, repeated_card] at hpair
  norm_num [Set.mem_Icc] at hpair

example : ¬ (oneRange pair).IsEpsilonSample points 1 0 := by
  rw [Hypergraph.isEpsilonSample_iff]
  rintro ⟨_, _, _, h, _, _⟩
  simp at h

example : ¬ (oneRange pair).IsEpsilonNet ∅ 1 0 := by
  rw [Hypergraph.isEpsilonNet_iff]
  rintro ⟨h, _, _, _, _⟩
  exact Finset.not_nonempty_empty h

example : ¬ (Hypergraph.trivialOn (∅ : Set ℕ)).IsEpsilonNet points 1 0 := by
  rw [Hypergraph.isEpsilonNet_iff]
  rintro ⟨_, h, _, _, _⟩
  exact h (by decide : 0 ∈ points)

example : ¬ (oneRange pair).IsEpsilonNet points 2 0 := by
  rw [Hypergraph.isEpsilonNet_iff]
  rintro ⟨_, _, h, _, _⟩
  norm_num [Set.mem_Icc] at h

example : ¬ (Hypergraph.trivialOn (points : Set ℕ)).IsEpsilonSample points 1 0 := by
  rw [Hypergraph.isEpsilonSample_iff]
  rintro ⟨_, _, _, h, _, _⟩
  simp at h

example : (Hypergraph.trivialOn (∅ : Set ℕ)).vcDim = 0 := by
  rw [Hypergraph.vcDim_eq_iSup_card, ENat.iSup_eq_zero]
  intro s
  have hY := (Hypergraph.setShatters_conceptClass_iff _ _).mp s.property
  rw [Hypergraph.edgeSet_restrict_of_subset _ (Set.empty_subset _)] at hY
  have he : (∅ : Set ℕ) ∈ (Hypergraph.trivialOn (∅ : Set ℕ)).edgeSet :=
    hY.symm ▸ Set.mem_powerset (Set.empty_subset _)
  exact he.elim

private abbrev full (α : Type*) : Hypergraph α := Hypergraph.completeOn (univ : Set α)

-- Directly realize each labeling, without using the range-space shattering theorem.
private theorem full_shatters {α : Type*} (Y : Set α) : SetShatters (full α).conceptClass Y := by
  intro t ht
  refine ⟨t.boolIndicator, (Hypergraph.boolIndicator_mem_conceptClass_iff _ _).2
    (Hypergraph.mem_completeOn.mpr (Set.subset_univ _)), ?_⟩
  rw [t.preimage_boolIndicator_true, Set.inter_eq_left.mpr ht]

example : ((oneRange pair).restrict ({1, 2} : Set ℕ)).edgeSet = {{1}} := by
  rw [Hypergraph.edgeSet_restrict_of_singleton _ _ oneRange_pair]
  congr 1
  ext a
  simp [pair]
  omega

example : (full Bool).vcDim = 2 := by
  rw [Hypergraph.vcDim_eq_iSup_card]
  apply le_antisymm
  · apply iSup_le
    intro s
    exact ENat.natCast_le_natCast.mpr (by simpa using Finset.card_le_univ s.val)
  · have h := le_iSup (fun s : {s : Finset Bool // SetShatters (full Bool).conceptClass ↑s} =>
      (s.val.card : ℕ∞)) ⟨Finset.univ, full_shatters _⟩
    simpa using h

example : (full ℕ).vcDim = ⊤ := by
  rw [Hypergraph.vcDim_eq_iSup_card, ENat.iSup_natCast_eq_top]
  rintro ⟨n, hn⟩
  have hsize : n + 1 ∈ Set.range (fun s : {s : Finset ℕ // SetShatters (full ℕ).conceptClass ↑s} =>
      s.val.card) := ⟨⟨Finset.range (n + 1), full_shatters _⟩, Finset.card_range _⟩
  exact Nat.not_succ_le_self n (hn hsize)

-- A client asks for shattering from a computation of the traces.
example : SetShatters (full Bool).conceptClass (univ : Set Bool) := by
  apply (Hypergraph.setShatters_conceptClass_iff _ _).2
  rw [Hypergraph.edgeSet_restrict_of_subset _ (Set.subset_univ _), Hypergraph.completeOn_edgeSet]

#print axioms Hypergraph.restrict
#print axioms Hypergraph.edgeSet_restrict_of_subset
#print axioms Hypergraph.edgeSet_restrict_of_singleton
#print axioms Hypergraph.conceptClass
#print axioms Hypergraph.boolIndicator_mem_conceptClass_iff
#print axioms Hypergraph.setShatters_conceptClass_iff
#print axioms Hypergraph.vcDim
#print axioms Hypergraph.vcDim_eq_iSup_card
#print axioms Hypergraph.rangeMass
#print axioms Hypergraph.rangeMass_eq_card_filter
#print axioms Hypergraph.IsEpsilonNet
#print axioms Hypergraph.isEpsilonNet_iff
#print axioms Hypergraph.IsEpsilonSample
#print axioms Hypergraph.isEpsilonSample_iff

end Cslib.Algorithms.Lean.Geometry
