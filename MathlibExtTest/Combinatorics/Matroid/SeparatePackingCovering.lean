/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Matroid.SeparatePackingCovering

namespace SeparatePackingCoveringTest

open Matroid Matroid.SeparatePackingCovering Set

private def choose (i : Bool) : Matroid Bool := uniqueBaseOn {i} univ

private lemma base_choose (i : Bool) : (choose i).IsBase {i} := by
  rw [choose, uniqueBaseOn_isBase_iff (subset_univ _)]

-- Both elements are covered, even though each matroid contributes only one.
private lemma choose_covers : FamilyCovering (univ : Set Bool) choose := by
  refine familyCovering_iff.mpr ⟨fun i ↦ {i}, fun i ↦ (base_choose i).indep, ?_⟩
  ext b
  simp

-- The same witnesses span their respective matroids and are pairwise disjoint.
private lemma choose_packs : FamilyPacking choose := by
  refine familyPacking_iff.mpr ⟨fun i ↦ {i}, ?_, fun i ↦ (base_choose i).spanning⟩
  intro i j hij
  simpa using hij

private def repeated : Bool → Matroid Bool := fun _ ↦ choose false

-- Repeating one of the matroids keeps both independent sets away from `true`.
private lemma repeated_does_not_cover : ¬ FamilyCovering (univ : Set Bool) repeated := by
  intro hc
  obtain ⟨I, hI, h⟩ := familyCovering_iff.mp hc
  have htrue : true ∈ ⋃ i, I i := by rw [h]; exact mem_univ _
  obtain ⟨i, hi⟩ := mem_iUnion.mp htrue
  have hsub := hI i
  rw [repeated, choose, uniqueBaseOn_indep_iff (subset_univ _)] at hsub
  simpa using hsub hi

private lemma base_restrict_choose (i : Bool) (Y : Set Bool) :
    (choose i ↾ Y).IsBase ({i} ∩ Y) := by
  rw [choose, uniqueBaseOn_restrict (subset_univ _), uniqueBaseOn_isBase_iff inter_subset_right]

private lemma choose_restrict_covers (Y : Set Bool) :
    FamilyCovering Y (fun i ↦ choose i ↾ Y) := by
  refine familyCovering_iff.mpr ⟨fun i ↦ {i} ∩ Y, fun i ↦ (base_restrict_choose i Y).indep, ?_⟩
  ext b
  simp only [mem_iUnion, mem_inter_iff, mem_singleton_iff]
  exact ⟨fun ⟨_, _, hb⟩ ↦ hb, fun hb ↦ ⟨b, rfl, hb⟩⟩

private lemma choose_restrict_packs (Y : Set Bool) :
    FamilyPacking (fun i ↦ choose i ↾ Y) := by
  refine familyPacking_iff.mpr ⟨fun i ↦ {i} ∩ Y, ?_, fun i ↦ (base_restrict_choose i Y).spanning⟩
  intro i j hij
  rw [disjoint_left]
  intro b hi hj
  exact hij ((mem_singleton_iff.mp hi.1).symm.trans (mem_singleton_iff.mp hj.1))

-- Restrictions of this family cover every subset, whether or not a packing is supplied.
example : CoveringCriterion (univ : Set Bool) choose := by
  exact coveringCriterion_iff.mpr ⟨fun _ Y _ _ ↦ choose_restrict_covers Y, fun _ ↦ choose_covers⟩

-- Both sides of the criterion fail for the repeated family: at `{true}`, the restricted
-- matroids pack with empty spanning sets, but the common loop cannot be covered.
example : CoveringCriterion (univ : Set Bool) repeated := by
  refine coveringCriterion_iff.mpr (iff_of_false repeated_does_not_cover ?_)
  intro h
  let Y : Set Bool := {true}
  have hs : ({false} : Set Bool) ∩ Y = ∅ := by
    ext b
    cases b <;> simp [Y]
  have hb : (choose false ↾ Y).IsBase ∅ := by
    rw [choose, uniqueBaseOn_restrict (subset_univ _), hs, uniqueBaseOn_isBase_iff (empty_subset _)]
  have hp : FamilyPacking (fun i ↦ repeated i ↾ Y) :=
    familyPacking_iff.mpr ⟨fun _ ↦ ∅, fun _ _ _ ↦ by simp, fun _ ↦ hb.spanning⟩
  obtain ⟨I, hI, hUnion⟩ := familyCovering_iff.mp (h Y (subset_univ _) hp)
  have htrue : true ∈ ⋃ i, I i := by rw [hUnion]; simp [Y]
  obtain ⟨i, hi⟩ := mem_iUnion.mp htrue
  have hsub := hI i
  rw [repeated, choose, uniqueBaseOn_restrict (subset_univ _), hs,
    uniqueBaseOn_indep_iff (empty_subset _)] at hsub
  simpa using hsub hi

private lemma choose_contractOnto (i : Bool) (Y : Set Bool) :
    ((choose i).dual ↾ Y).dual = choose i ↾ Y := by
  rw [choose, uniqueBaseOn_dual_eq, uniqueBaseOn_restrict sdiff_subset, uniqueBaseOn_dual_eq,
    uniqueBaseOn_restrict (subset_univ _)]
  congr 1
  ext b
  by_cases hb : b = i <;> by_cases hY : b ∈ Y <;> simp [hb, hY]

-- Contraction onto any subset of this family admits the required packing.
example : PackingCriterion (univ : Set Bool) choose := by
  refine packingCriterion_iff.mpr ⟨fun _ Y _ _ ↦ ?_, fun _ ↦ choose_packs⟩
  simpa only [choose_contractOnto] using choose_restrict_packs Y

private lemma repeated_does_not_pack : ¬ FamilyPacking repeated := by
  intro hp
  obtain ⟨S, hd, hs⟩ := familyPacking_iff.mp hp
  have hm (i : Bool) : false ∈ S i := by
    obtain ⟨B, hB, hBS⟩ := (hs i).exists_isBase_subset
    rw [repeated, choose, uniqueBaseOn_isBase_iff (subset_univ _)] at hB
    apply hBS
    simp [hB]
  exact disjoint_left.mp (hd (show (false : Bool) ≠ true by decide)) (hm false) (hm true)

-- Onto `∅` each matroid has the empty base, so the right side holds even though the family
-- itself does not pack. Contracting *by* `∅` would instead leave the unpackable family unchanged.
example : ¬ PackingCriterion (∅ : Set Bool) repeated := by
  intro hc
  apply repeated_does_not_pack
  apply (packingCriterion_iff.mp hc).mpr
  intro Y hY _
  have hY' : Y = ∅ := Set.subset_empty_iff.mp hY
  subst Y
  have hb : (choose false ↾ (∅ : Set Bool)).IsBase ∅ := by
    simpa only [inter_empty] using base_restrict_choose false ∅
  refine familyPacking_iff.mpr ⟨fun _ ↦ ∅, fun _ _ _ ↦ by simp, fun i ↦ ?_⟩
  simpa only [repeated, choose_contractOnto] using hb.spanning

-- Both singleton sets, and no other sets, are bases of this rank-one matroid.
private def rankOne : Matroid Bool :=
  Matroid.ofExistsFiniteIsBase univ (fun B ↦ ∃ i : Bool, B = {i})
    ⟨{false}, ⟨false, rfl⟩, finite_singleton false⟩
    (by
      rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩ a ha
      have hai : a = i := mem_singleton_iff.mp ha.1
      subst a
      have hij : i ≠ j := fun h ↦ ha.2 (mem_singleton_iff.mpr h)
      refine ⟨j, ⟨mem_singleton _, ?_⟩, j, ?_⟩
      · exact fun hj ↦ hij (mem_singleton_iff.mp hj).symm
      · simp)
    (fun _ _ ↦ subset_univ _)

private lemma rankOne_base (i : Bool) : rankOne.IsBase {i} := ⟨i, rfl⟩

private lemma rankOne_dual_base (i : Bool) : rankOne.dual.IsBase {i} := by
  have h : ({i} : Set Bool) ⊆ rankOne.E := subset_univ _
  rw [dual_isBase_iff h]
  have hcompl : rankOne.E \ {i} = {!i} := by
    change (univ : Set Bool) \ {i} = {!i}
    ext b
    cases i <;> cases b <;> simp
  rw [hcompl]
  exact rankOne_base (!i)

private def rankOnePair : Bool → Matroid Bool := fun _ ↦ rankOne

private lemma subsets_of_false {Y : Set Bool} (hY : Y ⊆ {false}) : Y = ∅ ∨ Y = {false} := by
  by_cases h : false ∈ Y
  · exact Or.inr (Subset.antisymm hY (singleton_subset_iff.mpr h))
  · refine Or.inl (subset_empty_iff.mp fun b hb ↦ ?_)
    have he : b = false := mem_singleton_iff.mp (hY hb)
    exact (h (he ▸ hb)).elim

private lemma covers_empty (M : Bool → Matroid Bool) : FamilyCovering ∅ M :=
  familyCovering_iff.mpr ⟨fun _ ↦ ∅, fun i ↦ (M i).empty_indep, by simp⟩

private lemma packed_loops (Y : Set Bool) : FamilyPacking (fun _ : Bool ↦ loopyOn Y) :=
  familyPacking_iff.mpr ⟨fun _ ↦ ∅, fun _ _ _ ↦ by simp,
    fun _ ↦ (loopyOn_isBase_iff.mpr rfl).spanning⟩

private lemma rankOne_restrict_singleton : rankOne ↾ ({false} : Set Bool) = freeOn {false} :=
  (rankOne_base false).indep.restrict_eq_freeOn

private lemma rankOne_contract_singleton : (rankOne.dual ↾ ({false} : Set Bool)).dual =
    loopyOn {false} := by
  rw [(rankOne_dual_base false).indep.restrict_eq_freeOn, freeOn_dual_eq]

-- Both restricted matroids need the same element to span, so their spanning sets cannot be disjoint.
example : ¬ FamilyPacking (fun _ : Bool ↦ rankOne ↾ ({false} : Set Bool)) := by
  intro hp
  obtain ⟨S, hd, hs⟩ := familyPacking_iff.mp hp
  have hmem (i : Bool) : false ∈ S i := by
    obtain ⟨B, hB, hBS⟩ := (hs i).exists_isBase_subset
    rw [rankOne_restrict_singleton, freeOn_isBase_iff] at hB
    exact hBS (hB ▸ mem_singleton false)
  exact disjoint_left.mp (hd (show (false : Bool) ≠ true by decide)) (hmem false) (hmem true)

-- The same element is a loop after contraction onto the singleton, so it cannot be covered.
example : ¬ FamilyCovering ({false} : Set Bool)
    (fun _ : Bool ↦ (rankOne.dual ↾ ({false} : Set Bool)).dual) := by
  intro hc
  obtain ⟨I, hI, hUnion⟩ := familyCovering_iff.mp hc
  have hf : false ∈ ⋃ i, I i := hUnion ▸ mem_singleton false
  obtain ⟨i, hi⟩ := mem_iUnion.mp hf
  have he := hI i
  rw [rankOne_contract_singleton, loopyOn_indep_iff] at he
  simp [he] at hi

-- The criterion holds with the pack-implies-cover direction, not with the implication reversed.
example : CoveringCriterion ({false} : Set Bool) rankOnePair := by
  have hc : FamilyCovering ({false} : Set Bool) rankOnePair :=
    familyCovering_iff.mpr ⟨fun _ ↦ {false}, fun _ ↦ (rankOne_base false).indep, by simp⟩
  refine coveringCriterion_iff.mpr ⟨fun _ Y hY _ ↦ ?_, fun _ ↦ hc⟩
  rcases subsets_of_false hY with rfl | rfl
  · exact covers_empty _
  have hr : rankOne ↾ ({false} : Set Bool) = freeOn {false} :=
    (rankOne_base false).indep.restrict_eq_freeOn
  simp only [rankOnePair, hr]
  exact familyCovering_iff.mpr ⟨fun _ ↦ {false}, fun _ ↦ freeOn_indep (Subset.rfl), by simp⟩

-- Onto the singleton, both contractions are all loops: they pack but do not cover it.
-- This time the criterion has the cover-implies-pack direction.
example : PackingCriterion ({false} : Set Bool) rankOnePair := by
  have hp : FamilyPacking rankOnePair := by
    refine familyPacking_iff.mpr ⟨fun i ↦ {i}, ?_, fun i ↦ (rankOne_base i).spanning⟩
    intro i j hij
    simpa using hij
  refine packingCriterion_iff.mpr ⟨fun _ Y hY _ ↦ ?_, fun _ ↦ hp⟩
  rcases subsets_of_false hY with rfl | rfl
  · have he : (rankOne.dual ↾ (∅ : Set Bool)).dual = loopyOn ∅ := by
      rw [rankOne.dual.empty_indep.restrict_eq_freeOn, freeOn_dual_eq]
    simpa only [rankOnePair, he] using packed_loops ∅
  have hr : (rankOne.dual ↾ ({false} : Set Bool)).dual = loopyOn {false} := by
    rw [(rankOne_dual_base false).indep.restrict_eq_freeOn, freeOn_dual_eq]
  simpa only [rankOnePair, hr] using packed_loops ({false} : Set Bool)

end SeparatePackingCoveringTest
