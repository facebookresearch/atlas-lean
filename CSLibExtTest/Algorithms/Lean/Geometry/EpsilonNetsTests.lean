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

private def oneRange (r : Set ℕ) : RangeSpace ℕ where
  ground := points
  ranges := {r ∩ points}
  ranges_subset := by
    intro t ht
    rw [Set.mem_singleton_iff.mp ht]
    exact Set.inter_subset_right

private theorem pair_subset_points : pair ⊆ (points : Set ℕ) := by
  intro a ha
  simp only [pair, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  rcases ha with rfl | rfl <;> decide

private theorem oneRange_pair : (oneRange pair).ranges = {pair} := by
  simp [oneRange, Set.inter_eq_left.mpr pair_subset_points]

private theorem pair_mem_ranges : pair ∈ (oneRange pair).ranges := by
  rw [oneRange_pair]
  simp

private theorem mass_pair : RangeSpace.rangeMass points pair = 1 / 2 := by
  classical
  have hfilter : points.filter (· ∈ pair) = {0, 1} := by
    ext a
    simp [points, pair]
    tauto
  have hits : ({0, 1} : Finset ℕ).card = 2 := by decide
  have total : points.card = 4 := by decide
  rw [RangeSpace.rangeMass_eq_card_filter, hfilter, hits, total]
  norm_num

example : RangeSpace.rangeMass (∅ : Finset ℕ) pair = 0 := by
  classical
  simp [RangeSpace.rangeMass_eq_card_filter]

-- Numerator and denominator are evaluated separately; duplicates contribute to both counts.
private def repeated : Multiset ℕ := 0 ::ₘ 0 ::ₘ 0 ::ₘ 2 ::ₘ 0

private theorem repeated_card : repeated.card = 4 := by decide

open scoped Classical in
private theorem repeated_hits : (repeated.filter (· ∈ pair)).card = 3 := by
  simp [repeated, pair]

example : (oneRange pair).IsEpsilonNet points (1 / 2) ({0} : Multiset ℕ) := by
  apply (RangeSpace.isEpsilonNet_iff _ _ _ _).2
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
  rw [RangeSpace.isEpsilonNet_iff]
  rintro ⟨_, _, _, _, h⟩
  apply h pair pair_mem_ranges (by rw [mass_pair])
  apply Set.disjoint_left.mpr
  intro a ha hap
  have ha' : a = 2 := Multiset.mem_singleton.mp ha
  subst a
  simp [pair] at hap

example : (oneRange pair).IsEpsilonNet points 1 0 := by
  apply (RangeSpace.isEpsilonNet_iff _ _ _ _).2
  refine ⟨by decide, Set.Subset.rfl, by norm_num [Set.mem_Icc], by simp, ?_⟩
  intro r hr hlarge
  rw [oneRange_pair] at hr
  have hr' : r = pair := Set.mem_singleton_iff.mp hr
  subst r
  rw [mass_pair] at hlarge
  norm_num at hlarge

example (N : Multiset ℕ) : ¬ (oneRange ∅).IsEpsilonNet points 0 N := by
  classical
  rw [RangeSpace.isEpsilonNet_iff]
  rintro ⟨_, _, _, _, h⟩
  have hr : (∅ : Set ℕ) ∈ (oneRange ∅).ranges := by simp [oneRange]
  exact h ∅ hr (by simp [RangeSpace.rangeMass_eq_card_filter]) (by simp)

example : ¬ (oneRange pair).IsEpsilonNet points 1 ({4} : Multiset ℕ) := by
  rw [RangeSpace.isEpsilonNet_iff]
  rintro ⟨_, _, _, hs, _⟩
  have h4 : 4 ∈ points := hs 4 (by simp)
  exact (by decide : 4 ∉ points) h4

example : (oneRange pair).IsEpsilonSample points (1 / 4) repeated := by
  apply (RangeSpace.isEpsilonSample_iff _ _ _ _).2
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
  rw [RangeSpace.isEpsilonSample_iff]
  rintro ⟨_, _, _, _, _, h⟩
  have hpair := h pair pair_mem_ranges
  rw [mass_pair, repeated_hits, repeated_card] at hpair
  norm_num [Set.mem_Icc] at hpair

example : ¬ (oneRange pair).IsEpsilonSample points 1 0 := by
  rw [RangeSpace.isEpsilonSample_iff]
  rintro ⟨_, _, _, h, _, _⟩
  simp at h

example : ¬ (oneRange pair).IsEpsilonNet ∅ 1 0 := by
  rw [RangeSpace.isEpsilonNet_iff]
  rintro ⟨h, _, _, _, _⟩
  exact Finset.not_nonempty_empty h

private def emptyFamily (X : Set ℕ) : RangeSpace ℕ where
  ground := X
  ranges := ∅
  ranges_subset := Set.empty_subset _

example : ¬ (emptyFamily ∅).IsEpsilonNet points 1 0 := by
  rw [RangeSpace.isEpsilonNet_iff]
  rintro ⟨_, h, _, _, _⟩
  exact h (by decide : 0 ∈ points)

example : ¬ (oneRange pair).IsEpsilonNet points 2 0 := by
  rw [RangeSpace.isEpsilonNet_iff]
  rintro ⟨_, _, h, _, _⟩
  norm_num [Set.mem_Icc] at h

example : ¬ (emptyFamily points).IsEpsilonSample points 1 0 := by
  rw [RangeSpace.isEpsilonSample_iff]
  rintro ⟨_, _, _, h, _, _⟩
  simp at h

example : (emptyFamily ∅).vcDim = 0 := by
  rw [RangeSpace.vcDim_eq_iSup_card, ENat.iSup_eq_zero]
  intro s
  have hY := (RangeSpace.setShatters_conceptClass_iff _ _).mp s.property
  rw [RangeSpace.ranges_restrict_of_subset _ (Set.empty_subset _)] at hY
  have he : (∅ : Set ℕ) ∈ (emptyFamily ∅).ranges :=
    hY.symm ▸ Set.mem_powerset (Set.empty_subset _)
  exact he.elim

private def full (α : Type*) : RangeSpace α where
  ground := univ
  ranges := univ
  ranges_subset := by simp

-- Directly realize each labeling, without using the range-space shattering theorem.
private theorem full_shatters {α : Type*} (Y : Set α) : SetShatters (full α).conceptClass Y := by
  intro t ht
  refine ⟨t.boolIndicator, (RangeSpace.boolIndicator_mem_conceptClass_iff _ _).2 (mem_univ _), ?_⟩
  rw [t.preimage_boolIndicator_true, Set.inter_eq_left.mpr ht]

example : ((oneRange pair).restrict ({1, 2} : Set ℕ)).ranges = {{1}} := by
  rw [RangeSpace.ranges_restrict_of_singleton _ _ oneRange_pair]
  congr 1
  ext a
  simp [pair]
  omega

example : (full Bool).vcDim = 2 := by
  rw [RangeSpace.vcDim_eq_iSup_card]
  apply le_antisymm
  · apply iSup_le
    intro s
    exact ENat.natCast_le_natCast.mpr (by simpa using Finset.card_le_univ s.val)
  · have h := le_iSup (fun s : {s : Finset Bool // SetShatters (full Bool).conceptClass ↑s} =>
      (s.val.card : ℕ∞)) ⟨Finset.univ, full_shatters _⟩
    simpa using h

example : (full ℕ).vcDim = ⊤ := by
  rw [RangeSpace.vcDim_eq_iSup_card, ENat.iSup_natCast_eq_top]
  rintro ⟨n, hn⟩
  have hsize : n + 1 ∈ Set.range (fun s : {s : Finset ℕ // SetShatters (full ℕ).conceptClass ↑s} =>
      s.val.card) := ⟨⟨Finset.range (n + 1), full_shatters _⟩, Finset.card_range _⟩
  exact Nat.not_succ_le_self n (hn hsize)

-- A client asks for shattering from a computation of the traces.
example : SetShatters (full Bool).conceptClass (univ : Set Bool) := by
  apply (RangeSpace.setShatters_conceptClass_iff _ _).2
  rw [RangeSpace.ranges_restrict_of_subset _ (Set.subset_univ _), Set.powerset_univ]
  rfl

#print axioms RangeSpace
#print axioms RangeSpace.restrict
#print axioms RangeSpace.ranges_restrict_of_subset
#print axioms RangeSpace.ranges_restrict_of_singleton
#print axioms RangeSpace.conceptClass
#print axioms RangeSpace.boolIndicator_mem_conceptClass_iff
#print axioms RangeSpace.setShatters_conceptClass_iff
#print axioms RangeSpace.vcDim
#print axioms RangeSpace.vcDim_eq_iSup_card
#print axioms RangeSpace.rangeMass
#print axioms RangeSpace.rangeMass_eq_card_filter
#print axioms RangeSpace.IsEpsilonNet
#print axioms RangeSpace.isEpsilonNet_iff
#print axioms RangeSpace.IsEpsilonSample
#print axioms RangeSpace.isEpsilonSample_iff

end Cslib.Algorithms.Lean.Geometry
