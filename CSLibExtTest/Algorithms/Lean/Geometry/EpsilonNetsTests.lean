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
reference and multiset intersections independently, then check hit and approximation thresholds,
including equality and empty or unsupported inputs. Full power sets test shattering and both
finite and unbounded VC dimension.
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

private theorem mass_pair : RangeSpace.rangeMass points pair = 1 / 2 := by
  rw [RangeSpace.rangeMass, Set.inter_eq_left.mpr pair_subset_points,
    show pair.ncard = 2 from Set.ncard_pair (by decide)]
  have h : points.card = 4 := by decide
  rw [h]
  norm_num

example : RangeSpace.rangeMass (∅ : Finset ℕ) pair = 0 := by simp [RangeSpace.rangeMass]

-- Numerator and denominator are evaluated separately; duplicates contribute to both counts.
private def repeated : Multiset ℕ := 0 ::ₘ 0 ::ₘ 0 ::ₘ 2 ::ₘ 0

private theorem repeated_card : repeated.card = 4 := by decide

open scoped Classical in
private theorem repeated_hits : (repeated.filter (· ∈ pair)).card = 3 := by
  simp [repeated, pair]

example : (oneRange pair).IsEpsilonNet points (1 / 2) ({0} : Multiset ℕ) := by
  refine ⟨by decide, Set.Subset.rfl, by norm_num [Set.mem_Icc], ?_, ?_⟩
  · intro a ha
    have ha' : a = 0 := Multiset.mem_singleton.mp ha
    subst a
    decide
  · intro r hr _
    rw [oneRange_pair] at hr
    have hr' : r = pair := Set.mem_singleton_iff.mp hr
    subst r
    exact ⟨0, by simp, by simp [pair]⟩

example : ¬ (oneRange pair).IsEpsilonNet points (1 / 2) ({2} : Multiset ℕ) := by
  rintro ⟨_, _, _, _, h⟩
  have hr : pair ∈ (oneRange pair).ranges := by rw [oneRange_pair]; simp
  obtain ⟨a, ha, hap⟩ := h pair hr (by rw [mass_pair])
  have ha' : a = 2 := Multiset.mem_singleton.mp ha
  subst a
  simp [pair] at hap

example : (oneRange pair).IsEpsilonNet points 1 0 := by
  refine ⟨by decide, Set.Subset.rfl, by norm_num [Set.mem_Icc], by simp, ?_⟩
  intro r hr hlarge
  rw [oneRange_pair] at hr
  have hr' : r = pair := Set.mem_singleton_iff.mp hr
  subst r
  rw [mass_pair] at hlarge
  norm_num at hlarge

example (N : Multiset ℕ) : ¬ (oneRange ∅).IsEpsilonNet points 0 N := by
  rintro ⟨_, _, _, _, h⟩
  have hr : (∅ : Set ℕ) ∈ (oneRange ∅).ranges := by simp [oneRange]
  obtain ⟨a, _, ha⟩ := h ∅ hr (by simp [RangeSpace.rangeMass])
  exact ha

example : ¬ (oneRange pair).IsEpsilonNet points 1 ({4} : Multiset ℕ) := by
  rintro ⟨_, _, _, hs, _⟩
  have h4 : 4 ∈ points := hs 4 (by simp)
  exact (by decide : 4 ∉ points) h4

example : (oneRange pair).IsEpsilonSample points (1 / 4) repeated := by
  refine ⟨by decide, Set.Subset.rfl, by norm_num [Set.mem_Icc], by decide, ?_, ?_⟩
  · intro a ha
    simp only [repeated, Multiset.mem_cons, Multiset.notMem_zero, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> decide
  · intro r hr
    rw [oneRange_pair] at hr
    have hr' : r = pair := Set.mem_singleton_iff.mp hr
    subst r
    rw [mass_pair, repeated_hits, repeated_card]
    norm_num

example : ¬ (oneRange pair).IsEpsilonSample points (1 / 8) repeated := by
  rintro ⟨_, _, _, _, _, h⟩
  have hr : pair ∈ (oneRange pair).ranges := by rw [oneRange_pair]; simp
  have hpair := h pair hr
  rw [mass_pair, repeated_hits, repeated_card] at hpair
  norm_num at hpair

example : ¬ (oneRange pair).IsEpsilonSample points 1 0 := by
  rintro ⟨_, _, _, h, _, _⟩
  exact h rfl

example : ¬ (oneRange pair).IsEpsilonNet ∅ 1 0 := by
  rintro ⟨h, _, _, _, _⟩
  exact Finset.not_nonempty_empty h

example : ¬ ((oneRange pair).restrict ∅).IsEpsilonNet points 1 0 := by
  rintro ⟨_, h, _, _, _⟩
  exact (h (by decide : 0 ∈ points)).2

example : ¬ (oneRange pair).IsEpsilonNet points 2 0 := by
  rintro ⟨_, _, h, _, _⟩
  norm_num [Set.mem_Icc] at h

private def emptyFamily : RangeSpace ℕ where
  ground := points
  ranges := ∅
  ranges_subset := Set.empty_subset _

example : ¬ emptyFamily.IsEpsilonSample points 1 0 := by
  rintro ⟨_, _, _, h, _, _⟩
  exact h rfl

example : emptyFamily.vcDim = 0 := by
  have hnever (Y : Set ℕ) : ¬ SetShatters emptyFamily.conceptClass Y := by
    intro h
    obtain ⟨c, hc, _⟩ := h ∅ (Set.empty_subset _)
    simp [RangeSpace.conceptClass, emptyFamily] at hc
  have hfin : HasFiniteVCDim emptyFamily.conceptClass :=
    hasFiniteVCDim_iff.mpr ⟨0, fun s h => (hnever s h).elim⟩
  simp [RangeSpace.vcDim, hfin, Cslib.MachineLearning.PACLearning.vcDim, hnever]

private def full (α : Type*) : RangeSpace α where
  ground := univ
  ranges := univ
  ranges_subset := by simp

-- Directly realize each labeling, without using the range-space shattering theorem.
private theorem full_shatters {α : Type*} (Y : Set α) : SetShatters (full α).conceptClass Y := by
  intro t ht
  refine ⟨t.boolIndicator, by simp [RangeSpace.conceptClass, full], ?_⟩
  rw [t.preimage_boolIndicator_true, Set.inter_eq_left.mpr ht]

example : ((oneRange pair).restrict ({1, 2} : Set ℕ)).ranges = {{1}} := by
  change (fun r : Set ℕ => r ∩ {1, 2}) '' (oneRange pair).ranges = {{1}}
  rw [oneRange_pair, Set.image_singleton]
  congr 1
  ext a
  simp [pair]
  omega

example : (full Bool).vcDim = 2 := by
  classical
  let C := (full Bool).conceptClass
  have hbound (s : Finset Bool) : s.card ≤ 2 := by
    simpa using Finset.card_le_univ s
  have hfin : HasFiniteVCDim C := hasFiniteVCDim_iff.mpr ⟨2, fun s _ => hbound s⟩
  have hw : 2 ∈ {n : ℕ | ∃ s : Finset Bool, s.card = n ∧ SetShatters C (s : Set Bool)} :=
    ⟨Finset.univ, by simp, full_shatters _⟩
  have hvc : Cslib.MachineLearning.PACLearning.vcDim C = 2 :=
    le_antisymm (csSup_le ⟨2, hw⟩ (fun _ ⟨s, hs, _⟩ => hs ▸ hbound s)) (le_csSup hfin hw)
  change (if HasFiniteVCDim C then (Cslib.MachineLearning.PACLearning.vcDim C : ℕ∞) else ⊤) = 2
  simp [hfin, hvc]

example : (full ℕ).vcDim = ⊤ := by
  have hfin : ¬ HasFiniteVCDim (full ℕ).conceptClass := by
    rw [hasFiniteVCDim_iff]
    rintro ⟨n, h⟩
    have hle := h (Finset.range (n + 1)) (full_shatters _)
    simp at hle
  simp [RangeSpace.vcDim, hfin]

-- A client asks for shattering from a computation of the traces.
example : SetShatters (full Bool).conceptClass (univ : Set Bool) := by
  apply (RangeSpace.setShatters_conceptClass_iff _ _).2
  simp only [RangeSpace.restrict, full, Set.inter_univ, Set.image_id', Set.powerset_univ]

#print axioms RangeSpace
#print axioms RangeSpace.restrict
#print axioms RangeSpace.conceptClass
#print axioms RangeSpace.setShatters_conceptClass_iff
#print axioms RangeSpace.vcDim
#print axioms RangeSpace.rangeMass
#print axioms RangeSpace.IsEpsilonNet
#print axioms RangeSpace.IsEpsilonSample

end Cslib.Algorithms.Lean.Geometry
