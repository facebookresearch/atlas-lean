/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.SetTheory.InfinitaryCombinatorics.PartitionRelation

open Cardinal Set MetaMathlibExt
open MathlibExt.Combinatorics.AlephOmegaPartitionSumErdosProblem1219Wanted (ArrowsPairs)

namespace MathlibExtTest

private noncomputable def twoColors : Bool ≃ (2 : Cardinal.{0}).ord.ToType :=
  Classical.choice (Cardinal.eq.mp (by simp))

-- With an infinite exponent and just one colour, the whole of ℕ is homogeneous.
example : PartitionRelation (ℵ₀ : Cardinal.{0}) ℵ₀ 1 (fun _ ↦ ℵ₀) := by
  obtain ⟨d⟩ : Nonempty (PUnit ≃ (1 : Cardinal.{0}).ord.ToType) := Cardinal.eq.mp (by simp)
  apply (partitionRelation_iff_forall_coloring (X := ℕ) (by simp) d).mpr
  exact ⟨by simp, fun _ ↦ ⟨one_le_aleph0, le_rfl, le_rfl⟩,
    fun _ ↦ ⟨PUnit.unit, univ, by simp, fun _ _ ↦ Subsingleton.elim _ _⟩⟩

-- Unequal targets distinguish the two colours: either a false singleton works or both
-- singletons have colour true, so the full ground type works.
example : PartitionRelation 2 1 2 (fun a ↦ if twoColors.symm a then 2 else 1) := by
  apply (partitionRelation_iff_forall_coloring mk_bool twoColors).mpr
  constructor
  · simp
  constructor
  · intro a
    cases a <;> simp
  intro c
  simp only [Equiv.symm_apply_apply]
  by_cases hf : ∃ s, c s = false
  · obtain ⟨s, hs⟩ := hf
    refine ⟨false, s.val, by simpa using s.property, fun t ht ↦ ?_⟩
    obtain ⟨x, hx⟩ := mk_set_eq_one_iff.mp s.property
    obtain ⟨y, hy⟩ := mk_set_eq_one_iff.mp t.property
    rw [hx, hy] at ht
    have hxy : y = x := by simpa using ht
    exact (congrArg c (Subtype.ext (hy.trans (hxy ▸ hx.symm)))).trans hs
  · refine ⟨true, univ, by simp, fun s _ ↦ ?_⟩
    cases h : c s
    · exact (hf ⟨s, h⟩).elim
    · rfl

private theorem bool_set_eq_univ {H : Set Bool} (hH : #H = 2) : H = Set.univ := by
  classical
  have mem (b : Bool) : b ∈ H := by
    by_contra hb
    have hsub : H ⊆ {(!b)} := by
      intro x hx
      cases b <;> cases x <;> simp_all
    have hh := mk_le_mk_of_subset hsub
    rw [hH, mk_singleton] at hh
    exact (not_le_of_gt (one_lt_two : (1 : Cardinal) < 2)) hh
  exact eq_univ_of_forall mem

-- For equal targets of two, splitting the singleton colours gives a negative arrow.
example : ¬ PartitionRelation.{0} 2 1 2 (fun _ ↦ 2) := by
  intro h
  classical
  let c (s : {s : Set Bool // #s = 1}) : Bool := decide (true ∈ s.val)
  obtain ⟨a, H, hH, hc⟩ := ((partitionRelation_iff_forall_coloring mk_bool twoColors).mp h).2.2 c
  rw [bool_set_eq_univ hH] at hc
  have htrue : true = a := by simpa [c] using hc ⟨{true}, mk_singleton true⟩ (subset_univ _)
  have hfalse : false = a := by simpa [c] using hc ⟨{false}, mk_singleton false⟩ (subset_univ _)
  exact Bool.noConfusion (htrue.trans hfalse.symm)

private theorem twoPairs : PartitionRelation.{0} 2 2 2 (fun _ ↦ 2) := by
  apply (partitionRelation_iff_forall_coloring mk_bool twoColors).mpr
  refine ⟨by simp, fun _ ↦ ⟨one_le_two, le_rfl, le_rfl⟩, fun c ↦ ?_⟩
  let top : {s : Set Bool // #s = 2} := ⟨univ, by simp⟩
  exact ⟨c top, univ, top.property, fun s _ ↦ congrArg c (Subtype.ext
    (bool_set_eq_univ s.property))⟩

-- Client: the pair special case agrees with the existing symmetric ordered-pair API.
example : ArrowsPairs 2 2 :=
  (partitionRelation_two_two_iff_arrowsPairs le_rfl le_rfl).mp twoPairs

end MathlibExtTest
