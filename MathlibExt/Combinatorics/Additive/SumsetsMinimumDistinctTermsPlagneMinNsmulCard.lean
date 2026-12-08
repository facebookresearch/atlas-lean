/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Order.Lattice.Nat
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.GroupTheory.GroupAction.Blocks

/-!
# Smallest iterated sumsets in cyclic groups

For `1 ≤ k ≤ m` and `1 ≤ h`, `plagne_min_nsmul_card` evaluates the smallest
cardinality of an `h`-fold sumset of a `k`-element subset of `ZMod m`.
Consecutive cosets give the upper bound. Kneser's addition theorem, applied
after saturating by the final sumset's stabilizer, gives the matching lower bound.

## References

* Jagannath Bhanja, *Sumsets with a Minimum Number of Distinct Terms*, INTEGERS 25 (2025),
  Article A12, Theorem 6 (Plagne) (`integers-2025-A12-thm-6`).
-/

/-
The private stabilizer and Kneser helpers are adapted from
`gdahia/ExtendingPollardForTRepresentableSums`, revision
`a8c8de3accd525025d9c5c17c9018b8a0d6dd57e`, files
`ExtendingPollardForTRepresentableSums/Kneser/MulStab.lean` and
`ExtendingPollardForTRepresentableSums/Kneser/Kneser.lean`.
Copyright (c) 2023 Mantas Bakšys, Yaël Dillies. All rights reserved.
Authors: Mantas Bakšys, Yaël Dillies.
Released under the Apache 2.0 license, as described in those sources' LICENSE.
-/

open Function MulAction
open scoped Pointwise

namespace Finset

local notation X " +ₛ " N => Finset.image (QuotientGroup.mk (s := N)) X
local notation X " +ˢ " N => Set.image (QuotientGroup.mk (s := N)) X

@[to_additive]
private instance mulStabMembership
    {α : Type*} [CommGroup α] [DecidableEq α] (s : Finset α) : DecidablePred (· ∈ stabilizer
    α (s : Set α)) :=
  fun a ↦ decidable_of_iff (a ∈ stabilizer α s) (by simp)

@[to_additive]
private def mulStab
    {α : Type*} [CommGroup α] [DecidableEq α] (s : Finset α) : Finset α := {a ∈ s / s | a • s = s}

@[to_additive (attr := simp)]
private lemma mem_mulStab
    {α : Type*} [CommGroup α] [DecidableEq α]
    {s : Finset α} {a : α} (hs : s.Nonempty) : a ∈ s.mulStab ↔ a • s = s := by
  rw [mulStab, mem_filter, mem_div, and_iff_right_of_imp]
  obtain ⟨b, hb⟩ := hs
  exact fun h ↦ ⟨_, by rw [← h]; exact smul_mem_smul_finset hb, _, hb, mul_div_cancel_right _ _⟩

@[to_additive]
private lemma mulStab_subset_div_right
    {α : Type*} [CommGroup α] [DecidableEq α]
    {s : Finset α} {a : α} (ha : a ∈ s) : s.mulStab ⊆ s / {a} := by
  refine fun b hb ↦ mem_div.2 ⟨_, ?_, _, mem_singleton_self _, mul_div_cancel_right _ _⟩
  rw [mem_mulStab ⟨a, ha⟩] at hb
  rw [← hb]
  exact smul_mem_smul_finset ha

@[to_additive (attr := simp)]
private lemma coe_mulStab
    {α : Type*} [CommGroup α] [DecidableEq α]
    {s : Finset α} (hs : s.Nonempty) : (s.mulStab : Set α) = stabilizer α (s : Set α) := by
  ext; simp [mem_mulStab hs]

@[to_additive]
private lemma mem_mulStab_iff_subset_smul_finset
    {α : Type*} [CommGroup α] [DecidableEq α]
    {s : Finset α} {a : α} (hs : s.Nonempty) : a ∈ s.mulStab ↔ s ⊆ a • s := by
  rw [← mem_coe, coe_mulStab hs, SetLike.mem_coe, stabilizer_coe_finset,
    mem_stabilizer_finset_iff_subset_smul_finset]

@[to_additive]
private lemma mem_mulStab_iff_smul_finset_subset
    {α : Type*} [CommGroup α] [DecidableEq α]
    {s : Finset α} {a : α} (hs : s.Nonempty) : a ∈ s.mulStab ↔ a • s ⊆ s := by
  rw [← mem_coe, coe_mulStab hs, SetLike.mem_coe, stabilizer_coe_finset,
    mem_stabilizer_finset_iff_smul_finset_subset]

@[to_additive]
private lemma mem_mulStab'
    {α : Type*} [CommGroup α] [DecidableEq α]
    {s : Finset α} {a : α} (hs : s.Nonempty) : a ∈ s.mulStab ↔ ∀ ⦃b⦄, b ∈ s → a • b ∈ s := by
  rw [← mem_coe, coe_mulStab hs, SetLike.mem_coe, stabilizer_coe_finset, mem_stabilizer_finset']

@[to_additive (attr := simp)]
private lemma mulStab_empty
    {α : Type*} [CommGroup α] [DecidableEq α] : mulStab (∅ : Finset α) = ∅ := by
  simp [mulStab]

@[to_additive]
private lemma Nonempty.of_mulStab
    {α : Type*} [CommGroup α] [DecidableEq α]
    {s : Finset α} : s.mulStab.Nonempty → s.Nonempty := by
  simp_rw [nonempty_iff_ne_empty, not_imp_not]; rintro rfl; exact mulStab_empty

@[to_additive (attr := simp)]
private lemma one_mem_mulStab
    {α : Type*} [CommGroup α] [DecidableEq α]
    {s : Finset α} : (1 : α) ∈ s.mulStab ↔ s.Nonempty :=
  ⟨fun h ↦ Nonempty.of_mulStab ⟨_, h⟩, fun h ↦ (mem_mulStab h).2 <| one_smul _ _⟩

@[to_additive]
private lemma Nonempty.one_mem_mulStab
    {α : Type*} [CommGroup α] [DecidableEq α]
    {s : Finset α} (h : s.Nonempty) : (1 : α) ∈ s.mulStab :=
  Finset.one_mem_mulStab.mpr h

@[to_additive]
private lemma Nonempty.mulStab
    {α : Type*} [CommGroup α] [DecidableEq α]
    {s : Finset α} (h : s.Nonempty) : s.mulStab.Nonempty := ⟨_, h.one_mem_mulStab⟩

@[to_additive]
private lemma Nonempty.mulStab_nontrivial
    {α : Type*} [CommGroup α] [DecidableEq α]
    {s : Finset α} (h : s.Nonempty) : s.mulStab.Nontrivial ↔ s.mulStab ≠ 1 :=
  nontrivial_iff_ne_singleton h.one_mem_mulStab

@[to_additive]
private lemma subset_mulStab_mul_left
    {α : Type*} [CommGroup α] [DecidableEq α]
    {s t : Finset α} (ht : t.Nonempty) : s.mulStab ⊆ (s * t).mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  simp_rw [subset_iff, mem_mulStab hs, mem_mulStab (hs.mul ht)]
  rintro a h
  rw [← smul_mul_assoc, h]

@[to_additive (attr := simp)]
private lemma mulStab_mul
    {α : Type*} [CommGroup α] [DecidableEq α] (s : Finset α) : s.mulStab * s = s := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · exact mul_empty _
  · simp only [← coe_inj, hs, coe_mul, coe_mulStab, stabilizer_mul_self]

@[to_additive]
private lemma mul_subset_right_iff
    {α : Type*} [CommGroup α] [DecidableEq α]
    {s t : Finset α} (ht : t.Nonempty) : s * t ⊆ t ↔ s ⊆ t.mulStab := by
  simp_rw [← smul_eq_mul, ← biUnion_smul_finset, biUnion_subset,
    ← mem_mulStab_iff_smul_finset_subset ht, subset_iff]

@[to_additive]
private lemma smul_mulStab
    {α : Type*} [CommGroup α] [DecidableEq α]
    {s : Finset α} {a : α} (ha : a ∈ s.mulStab) : a • s.mulStab = s.mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  rw [← mem_coe, coe_mulStab hs, SetLike.mem_coe] at ha
  rw [← coe_inj, coe_smul_finset, coe_mulStab hs, smul_coe_set ha]

@[to_additive (attr := simp)]
private lemma mulStab_mul_mulStab
    {α : Type*} [CommGroup α] [DecidableEq α] (s : Finset α) : s.mulStab * s.mulStab =
    s.mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  · simp_rw [← smul_eq_mul, ← biUnion_smul_finset, biUnion_congr rfl fun _ ↦ smul_mulStab,
      ← sup_eq_biUnion, sup_const hs.mulStab]

@[to_additive]
private lemma inter_mulStab_subset_mulStab_union
    {α : Type*} [CommGroup α] [DecidableEq α]
    {s t : Finset α} : s.mulStab ∩ t.mulStab ⊆ (s ∪ t).mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  intro x hx
  rw [mem_mulStab (hs.mono subset_union_left), smul_finset_union,
    (mem_mulStab hs).mp (mem_of_mem_inter_left hx),
    (mem_mulStab ht).mp (mem_of_mem_inter_right hx)]

@[to_additive]
private lemma subset_mulStab_mul_right
    {α : Type*} [CommGroup α] [DecidableEq α]
    {s t : Finset α} (hs : s.Nonempty) : t.mulStab ⊆ (s * t).mulStab := by
  rw [mul_comm]; exact subset_mulStab_mul_left hs

@[to_additive (attr := simp)]
private lemma mul_mulStab
    {α : Type*} [CommGroup α] [DecidableEq α] (s : Finset α) : s * s.mulStab = s := by
  rw [mul_comm]; exact mulStab_mul _

@[to_additive]
private lemma smul_finset_mulStab_subset
    {α : Type*} [CommGroup α] [DecidableEq α]
    {s : Finset α} {a : α} (ha : a ∈ s) : a • s.mulStab ⊆ s :=
  (smul_finset_subset_smul ha).trans s.mul_mulStab.subset

@[to_additive]
private lemma mul_subset_left_iff
    {α : Type*} [CommGroup α] [DecidableEq α]
    {s t : Finset α} (hs : s.Nonempty) : s * t ⊆ s ↔ t ⊆ s.mulStab := by
  rw [mul_comm, mul_subset_right_iff hs]

@[to_additive (attr := simp)]
private lemma mulStab_smul
    {α : Type*} [CommGroup α] [DecidableEq α] (a : α) (s : Finset α) : (a • s).mulStab =
    s.mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  · rw [← coe_inj, coe_mulStab hs, coe_mulStab hs.smul_finset, stabilizer_coe_finset,
    stabilizer_coe_finset, stabilizer_smul_eq_right]

@[to_additive]
private lemma mulStab_image_coe_quotient
    {α : Type*} [CommGroup α] [DecidableEq α]
    {s : Finset α} (hs : s.Nonempty) :
    (s.image (↑) : Finset (α ⧸ stabilizer α (s : Set α))).mulStab = 1 := by
  simp_rw [← coe_inj, coe_mulStab (hs.image _), coe_image, coe_one]
  rw [stabilizer_image_coe_quotient, Subgroup.coe_bot, Set.singleton_one]

@[to_additive]
private lemma preimage_image_quotientMk_stabilizer_eq_mul_mulStab
    {α : Type*} [CommGroup α] [DecidableEq α]
    {t : Finset α} (ht : t.Nonempty) (s : Finset α) :
    QuotientGroup.mk ⁻¹' (s +ˢ stabilizer α (t : Set α)) = s * t.mulStab := by
  rw [QuotientGroup.preimage_image_mk_eq_mul, coe_mulStab ht, stabilizer_coe_finset]

@[to_additive]
private lemma preimage_image_quotientMk_mulStabilizer
    {α : Type*} [CommGroup α] (s : Finset α) :
    QuotientGroup.mk ⁻¹' (s +ˢ stabilizer α (s : Set α)) = s := by
  classical
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  · rw [preimage_image_quotientMk_stabilizer_eq_mul_mulStab hs s, ← coe_mul, mul_mulStab]

@[to_additive]
private lemma pairwiseDisjoint_smul_finset_mulStab
    {α : Type*} [CommGroup α] [DecidableEq α] (s : Finset α) :
    (Set.range fun a : α ↦ a • s.mulStab).PairwiseDisjoint id := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  simp only [onFun, id_eq]
  simp_rw [← disjoint_coe, ← coe_injective.ne_iff, coe_smul_finset, coe_mulStab hs]
  exact fun h ↦ isBlock_subgroup h

@[to_additive]
private lemma disjoint_smul_finset_mulStab_mul_mulStab
    {α : Type*} [CommGroup α] [DecidableEq α]
    {s t : Finset α} {a : α} :
    ¬a • s.mulStab ⊆ t * s.mulStab → Disjoint (a • s.mulStab) (t * s.mulStab) := by
  simp_rw [@not_imp_comm (_ ≤ _), ← smul_eq_mul, ← biUnion_smul_finset, disjoint_biUnion_right,
    Classical.not_forall]
  rintro ⟨b, hb, h⟩
  rw [s.pairwiseDisjoint_smul_finset_mulStab.eq (Set.mem_range_self _) (Set.mem_range_self _) h]
  exact subset_biUnion_of_mem (· • mulStab s) hb

@[to_additive]
private lemma card_mulStab_dvd_card_mul_mulStab
    {α : Type*} [CommGroup α] [DecidableEq α] (s t : Finset α) : #t.mulStab ∣ #(s * t.mulStab) :=
  card_dvd_card_smul_right <|
    t.pairwiseDisjoint_smul_finset_mulStab.subset <| Set.image_subset_range _ _

@[to_additive (attr := implicit_reducible)]
private def fintypeStabilizerOfMulStab
    {α : Type*} [CommGroup α] [DecidableEq α]
    {s : Finset α} (hs : s.Nonempty) : Fintype (stabilizer α s) where
  elems := s.mulStab.attach.map
    ⟨Subtype.map id fun _ ↦ (mem_mulStab hs).1, Subtype.map_injective _ injective_id⟩
  complete a := mem_map.2
    ⟨⟨_, (mem_mulStab hs).2 a.2⟩, mem_attach _ ⟨_, (mem_mulStab hs).2 a.2⟩, Subtype.ext rfl⟩

@[to_additive]
private lemma card_mulStab_dvd_card_mulStab
    {α : Type*} [CommGroup α] [DecidableEq α]
    {s t : Finset α} (hs : s.Nonempty) (h : s.mulStab ⊆ t.mulStab) :
    #s.mulStab ∣ #t.mulStab := by
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  rw [← coe_subset, coe_mulStab hs, coe_mulStab ht, SetLike.coe_subset_coe] at h
  let : Fintype (stabilizer α s) := fintypeStabilizerOfMulStab hs
  let : Fintype (stabilizer α t) := fintypeStabilizerOfMulStab ht
  convert Subgroup.card_dvd_of_le h using 1
  · simp only [stabilizer_coe_finset, Nat.card_eq_fintype_card]
    change _ = #(s.mulStab.attach.map
    ⟨Subtype.map id fun _ ↦ (mem_mulStab hs).1, Subtype.map_injective _ injective_id⟩)
    simp
  · simp only [stabilizer_coe_finset, Nat.card_eq_fintype_card]
    change _ = #(t.mulStab.attach.map
      ⟨Subtype.map id fun _ ↦ (mem_mulStab ht).1, Subtype.map_injective _ injective_id⟩)
    simp

@[to_additive]
private lemma card_mulStab_mul_card_image_coe'
    {α : Type*} [CommGroup α] [DecidableEq α] (s t : Finset α)
    [DecidableEq (α ⧸ stabilizer α (t : Set α))] :
    #t.mulStab * #(s +ₛ stabilizer α (t : Set α)) = #(s * t.mulStab) := by
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  have := QuotientGroup.preimageMkEquivSubgroupProdSet _ (s +ˢ stabilizer α (t : Set α))
  have that : ↥(stabilizer α (t : Set α)) = ↥t.mulStab := by
    rw [← SetLike.coe_sort_coe, ← coe_mulStab ht, Finset.coe_sort_coe]
  have temp := this.trans ((Equiv.cast that).prodCongr (Equiv.refl _))
  rw [preimage_image_quotientMk_stabilizer_eq_mul_mulStab ht] at temp
  simpa only [coe_sort_coe, ← coe_mul, Fintype.card_prod, Fintype.card_coe, Fintype.card_ofFinset,
    toFinset_coe, mem_image, Set.mem_image, mem_coe, forall_const, eq_comm]
    using Fintype.card_congr temp

@[to_additive]
private lemma card_mul_card_eq_mulStab_card_mul_coe
    {α : Type*} [CommGroup α] [DecidableEq α] (s t : Finset α) :
    #(s * t) = #(s * t).mulStab * #((s * t) +ₛ stabilizer α (↑(s * t) : Set α)) := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  have := QuotientGroup.preimageMkEquivSubgroupProdSet _ <|
    ↑(s * t) +ˢ stabilizer α (↑(s * t) : Set α)
  have that : ↥(stabilizer α (↑(s * t) : Set α)) = ↥(s * t).mulStab := by
    rw [← SetLike.coe_sort_coe, ← coe_mulStab (hs.mul ht), Finset.coe_sort_coe]
  have temp := this.trans <| (Equiv.cast that).prodCongr (Equiv.refl _)
  rw [preimage_image_quotientMk_mulStabilizer] at temp
  simpa [-coe_mul] using Fintype.card_congr temp

@[to_additive]
private lemma mulStab_mul_ssubset_mulStab
    {α : Type*} [CommGroup α] [DecidableEq α]
    {s t C : Finset α} {a b : α} (hs₁ : (s ∩ a • C.mulStab).Nonempty)
    (ht₁ : (t ∩ b • C.mulStab).Nonempty) (hab : ¬(a * b) • C.mulStab ⊆ s * t) :
    (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab ⊂ C.mulStab := by
  have hCne : C.Nonempty := by
    contrapose! hab
    simp only [hab, mulStab_empty, smul_finset_empty, empty_subset]
  obtain ⟨x, hx⟩ := hs₁
  obtain ⟨y, hy⟩ := ht₁
  obtain ⟨c, hc, hac⟩ := mem_smul_finset.mp (mem_of_mem_inter_right hx)
  obtain ⟨d, hd, had⟩ := mem_smul_finset.mp (mem_of_mem_inter_right hy)
  have hsubset : (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab ⊆ C.mulStab := by
    have hxymem : x * y ∈ s ∩ a • C.mulStab * (t ∩ b • C.mulStab) := mul_mem_mul hx hy
    apply subset_trans (mulStab_subset_div_right hxymem)
    have : s ∩ a • C.mulStab * (t ∩ b • C.mulStab) ⊆ (x * y) • C.mulStab := by
      apply subset_trans (mul_subset_mul inter_subset_right inter_subset_right)
      rw [smul_mul_smul_comm]
      rw [← hac, ← had, smul_mul_smul_comm, smul_assoc]
      apply smul_finset_subset_smul_finset
      rw [← smul_smul]
      rw [mul_subset_iff]
      intro x hx y hy
      rw [smul_mulStab hd, smul_mulStab hc, mem_mulStab hCne, ← smul_smul,
        (mem_mulStab hCne).mp hy, (mem_mulStab hCne).mp hx]
    apply subset_trans (div_subset_div_right this) _
    simp [singleton_mul, div_eq_inv_mul, smul_smul, mul_assoc]
  have : (a * b) • C.mulStab = (a * c * (b * d)) • C.mulStab := by
    rw [smul_eq_iff_eq_inv_smul, ← smul_assoc, smul_eq_mul, mul_assoc, mul_comm c _, ← mul_assoc, ←
      mul_assoc, ← mul_assoc, mul_assoc _ a b, inv_mul_cancel (a * b), one_mul, ← smul_eq_mul,
      smul_assoc, smul_mulStab hc, smul_mulStab hd]
  have hsub : s ∩ a • C.mulStab * (t ∩ b • C.mulStab) ⊆ (a * b) • C.mulStab := by
    apply subset_trans (mul_subset_mul inter_subset_right inter_subset_right)
    simp only [smul_mul_smul_comm, mulStab_mul_mulStab, subset_refl]
  have hxy : x * y ∈ s ∩ a • C.mulStab * (t ∩ b • C.mulStab) := mul_mem_mul hx hy
  rw [this] at hsub
  rw [this] at hab
  obtain ⟨z, hz, hzst⟩ := not_subset.1 hab
  obtain ⟨w, hw, hwz⟩ := mem_smul_finset.mp hz
  refine (Finset.ssubset_iff_of_subset hsubset).mpr ⟨w, hw, ?_⟩
  rw [mem_mulStab' ⟨x * y, hxy⟩]
  push Not
  refine ⟨a * c * (b * d), by simp_all, ?_⟩
  rw [smul_eq_mul, mul_comm w, ← smul_eq_mul (b := w), hwz]
  exact notMem_mono (mul_subset_mul inter_subset_left inter_subset_left) hzst

@[to_additive]
private lemma mulStab_union
    {α : Type*} [CommGroup α] [DecidableEq α]
    {s t C : Finset α} {a b : α} (hs₁ : (s ∩ a • C.mulStab).Nonempty) (ht₁ : (t ∩ b •
    C.mulStab).Nonempty)
    (hab : ¬(a * b) • C.mulStab ⊆ s * t)
    (hC : Disjoint C (s ∩ a • C.mulStab * (t ∩ b • C.mulStab))) :
    (C ∪ s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab =
      (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab := by
  obtain rfl | hCne := C.eq_empty_or_nonempty
  · simp
  refine
    ((subset_inter (mulStab_mul_ssubset_mulStab hs₁ ht₁ hab).subset Subset.rfl).trans
          inter_mulStab_subset_mulStab_union).antisymm'
      fun x hx => ?_
  replace hx := (mem_mulStab <| (hs₁.mul ht₁).mono subset_union_right).mp hx
  rw [smul_finset_union] at hx
  suffices hxC : x ∈ C.mulStab by
    rw [(mem_mulStab hCne).mp hxC] at hx
    rw [mem_mulStab_iff_subset_smul_finset (hs₁.mul ht₁)]
    exact hC.symm.left_le_of_le_sup_left (le_sup_right.trans hx.ge)
  rw [mem_mulStab_iff_smul_finset_subset hCne]
  obtain h | h := disjoint_or_nonempty_inter (x • C) (s ∩ a • C.mulStab * (t ∩ b • C.mulStab))
  · exact h.left_le_of_le_sup_right (le_sup_left.trans_eq hx)
  have hUn :
    ((C.biUnion fun y => x • y • C.mulStab) ∩
        (s ∩ a • C.mulStab * (t ∩ b • C.mulStab))).Nonempty := by
    have : (x • C.biUnion fun y => y • C.mulStab) = C.biUnion fun y => x • y • C.mulStab :=
      biUnion_image
    simpa [← this]
  simp_rw [biUnion_inter, biUnion_nonempty, ← smul_assoc, smul_eq_mul] at hUn
  obtain ⟨y, hy, hyne⟩ := hUn
  have hxyCsubC : (x * y) • C.mulStab ⊆ x • C := by
    rw [← smul_eq_mul, smul_assoc, smul_finset_subset_smul_finset_iff]
    exact smul_finset_mulStab_subset hy
  have hxyC : Disjoint ((x * y) • C.mulStab) C := by
    convert disjoint_smul_finset_mulStab_mul_mulStab fun hxyC => _
    · exact C.mul_mulStab.symm
    rw [mul_mulStab] at hxyC
    exact hyne.not_disjoint (hC.mono_left hxyC)
  have hxysub : (x * y) • C.mulStab ⊆ s ∩ a • C.mulStab * (t ∩ b • C.mulStab) :=
    hxyC.left_le_of_le_sup_left (hxyCsubC.trans <| subset_union_left.trans hx.subset)
  suffices s ∩ a • C.mulStab * (t ∩ b • C.mulStab) ⊂ (a * b) • C.mulStab by
    have := (card_le_card hxysub).not_gt ((card_lt_card this).trans_eq ?_)
    · cases this
    · simp_rw [card_smul_finset]
  apply ssubset_of_subset_not_subset
  · refine (mul_subset_mul inter_subset_right inter_subset_right).trans ?_
    simp only [smul_mul_smul_comm, mulStab_mul_mulStab, subset_refl]
  · contrapose hab
    exact hab.trans (mul_subset_mul inter_subset_left inter_subset_left)

@[to_additive]
private lemma mul_aux1
    {α : Type*} [CommGroup α] [DecidableEq α]
    {s s' t t' C : Finset α}
    (ih : #(s' * (s' * t').mulStab) + #(t' * (s' * t').mulStab) ≤ #(s' * t') + #(s' *
    t').mulStab)
    (hconv : #(s ∩ t) + #((s ∪ t) * C.mulStab) ≤ #C + #C.mulStab)
    (hnotconv :
      #(C ∪ s' * t') + #(C ∪ s' * t').mulStab < #(s ∩ t) + #((s ∪ t) * (C ∪ s' * t').mulStab))
    (hCun : (C ∪ s' * t').mulStab = (s' * t').mulStab) (hdisj : Disjoint C (s' * t')) :
    (#((s ∪ t) * C.mulStab) - #((s ∪ t) * (s' * t').mulStab) : ℤ) <
      #C.mulStab - #(s' * (s' * t').mulStab) - #(t' * (s' * t').mulStab) := by
  set H := C.mulStab
  set H' := (s' * t').mulStab
  set C' := C ∪ s' * t'
  zify at hconv hnotconv ih
  calc
    (#((s ∪ t) * H) - #((s ∪ t) * H') : ℤ) < #C + #H - #(s ∩ t) - (#C' + #H' - #(s ∩ t)) := by
      rw [← hCun]
      linarith [hconv, hnotconv]
    _ = #H - #(s' * t') - #H' := by
      rw [card_union_of_disjoint hdisj, Int.natCast_add]
      abel
    _ ≤ #H - #(s' * H') - #(t' * H') := by linarith [ih]

@[to_additive]
private lemma disjoint_smul_mulStab
    {α : Type*} [CommGroup α] [DecidableEq α]
    {s t : Finset α} {a : α} (hst : s ⊆ t) (has : ¬a • s.mulStab ⊆ t) :
    Disjoint s (a • s.mulStab) := by
  suffices Disjoint (a • s.mulStab) (s * s.mulStab) by
    simpa [mul_comm, disjoint_comm, mulStab_mul]
  apply disjoint_smul_finset_mulStab_mul_mulStab
  rw [mul_comm, mulStab_mul]
  contrapose has
  exact subset_trans has hst

@[to_additive]
private lemma disjoint_mul_sub_card_le
    {α : Type*} [CommGroup α] [DecidableEq α] {a : α} (b : α) {s t C : Finset α} (has : a ∈ s)
    (hsC : Disjoint t (a • C.mulStab))
    (hst : (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab ⊆ C.mulStab) :
    (#C.mulStab : ℤ) -
        #(s ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab) ≤
      #((s ∪ t) * C.mulStab) -
        #((s ∪ t) * (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab) := by
  obtain rfl | hC := C.eq_empty_or_nonempty
  · simp
  calc
    (#C.mulStab : ℤ) -
          #(s ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab) =
        #(a • C.mulStab \
            (s ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab)) := by
      rw [card_sdiff_of_subset
          (subset_trans (mul_subset_mul_left hst)
            (subset_trans (mul_subset_mul_right inter_subset_right) _)),
        card_smul_finset, Int.ofNat_sub]
      · apply le_trans (card_le_card (mul_subset_mul_left hst))
        apply
          le_trans (card_le_card inter_mul_subset)
            (le_of_le_of_eq (card_le_card inter_subset_right) _)
        rw [smul_mul_assoc, mulStab_mul_mulStab, card_smul_finset]
      · simp only [smul_mul_assoc, mulStab_mul_mulStab, Subset.rfl]
    _ ≤ #((s ∪ t) * C.mulStab) -
          #((s ∪ t) * (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab) := by
      rw [← Int.ofNat_sub (card_le_card (mul_subset_mul_left hst)),
        ← card_sdiff_of_subset (mul_subset_mul_left hst)]
      norm_cast
      gcongr #?_
      refine fun x hx => mem_sdiff.mpr ⟨?_, ?_⟩
      · apply smul_finset_subset_smul (mem_union_left t has) (mem_sdiff.mp hx).1
      have hx' := (mem_sdiff.mp hx).2
      contrapose hx'
      obtain ⟨y, hyst, d, hd, hxyd⟩ := mem_mul.mp hx'
      obtain ⟨c, hc, hcx⟩ := mem_smul_finset.mp (mem_sdiff.mp hx).1
      rw [← hcx, ← eq_mul_inv_iff_mul_eq] at hxyd
      have hyC : y ∈ a • C.mulStab := by
        rw [hxyd, smul_mul_assoc, smul_mem_smul_finset_iff, ← mulStab_mul_mulStab]
        apply mul_mem_mul hc ((mem_mulStab hC).mpr (inv_smul_eq_iff.mpr _))
        exact Eq.symm ((mem_mulStab hC).mp (hst hd))
      replace hyst : y ∈ s := by
        apply or_iff_not_imp_right.mp (mem_union.mp hyst)
        contrapose hsC
        exact not_disjoint_iff.mpr ⟨y, hsC, hyC⟩
      rw [eq_mul_inv_iff_mul_eq, hcx] at hxyd
      rw [← hxyd]
      exact mul_mem_mul (mem_inter.mpr ⟨hyst, hyC⟩) hd

@[to_additive]
private lemma inter_mul_sub_card_le
    {α : Type*} [CommGroup α] [DecidableEq α] {a : α} {s t C : Finset α} (has : a ∈ s)
    (hst : (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab ⊆ C.mulStab) :
    (#C.mulStab : ℤ) -
          #(s ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) -
        #(t ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) ≤
      #((s ∪ t) * C.mulStab) -
        #((s ∪ t) * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) := by
  obtain rfl | hC := C.eq_empty_or_nonempty
  · simp
  calc
    (#C.mulStab : ℤ) -
            #(s ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) -
          #(t ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) ≤
        #(a • C.mulStab \
            ((s ∩ a • C.mulStab ∪ t ∩ a • C.mulStab) *
              (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab)) := by
      rw [card_sdiff_of_subset, Int.ofNat_sub (card_le_card _), card_smul_finset]
      · grw [union_mul, le_sub_iff_add_le, card_union_le]
        norm_num
      all_goals
        apply subset_trans (mul_subset_mul_left hst)
        rw [← union_inter_distrib_right]
        refine subset_trans (mul_subset_mul_right inter_subset_right) ?_
        simp only [smul_mul_assoc, mulStab_mul_mulStab, Subset.rfl]
    _ ≤ #((s ∪ t) * C.mulStab) -
          #((s ∪ t) * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) := by
      rw [← Int.ofNat_sub (card_le_card (mul_subset_mul_left hst)),
        ← card_sdiff_of_subset (mul_subset_mul_left hst)]
      norm_cast
      apply card_le_card
      refine fun x hx => mem_sdiff.mpr ⟨?_, ?_⟩
      · apply smul_finset_subset_smul (mem_union_left t has) (mem_sdiff.mp hx).1
      have hx' := (mem_sdiff.mp hx).2
      contrapose hx'
      rw [← union_inter_distrib_right]
      obtain ⟨y, hyst, d, hd, hxyd⟩ := mem_mul.mp hx'
      obtain ⟨c, hc, hcx⟩ := mem_smul_finset.mp (mem_sdiff.mp hx).1
      rw [← hcx, ← eq_mul_inv_iff_mul_eq] at hxyd
      have hyC : y ∈ a • C.mulStab := by
        rw [hxyd, smul_mul_assoc, smul_mem_smul_finset_iff, ← mulStab_mul_mulStab]
        apply mul_mem_mul hc ((mem_mulStab hC).mpr (inv_smul_eq_iff.mpr _))
        exact Eq.symm ((mem_mulStab hC).mp (hst hd))
      rw [eq_mul_inv_iff_mul_eq, hcx] at hxyd
      rw [← hxyd]
      exact mul_mem_mul (mem_inter.mpr ⟨hyst, hyC⟩) hd

@[to_additive sumset_card_lt]
private lemma product_card_lt
    {α : Type*} [CommGroup α] [DecidableEq α]
    {s s' t t' C : Finset α} (hC : C.Nonempty) (hs : s' ⊆ s) (ht : t' ⊆ t)
    (hCst : C ⊆ s * t) (hCst' : Disjoint C (s' * t')) :
    #(s' * t') + #s' < #(s * t) + #s :=
  add_lt_add_of_lt_of_le
      (by
        rw [← tsub_pos_iff_lt, ← card_sdiff_of_subset (mul_subset_mul hs ht), card_pos]
        exact hC.mono (subset_sdiff.2 ⟨hCst, hCst'⟩)) <|
    card_le_card hs

@[to_additive]
private theorem mul_kneser
    {α : Type*} [CommGroup α] [DecidableEq α] (s t : Finset α) :
    #(s * (s * t).mulStab) + #(t * (s * t).mulStab)
      ≤ #(s * t) + #(s * t).mulStab := by
  set n : ℕ := #(s * t) + #s with hn
  clear_value n
  induction n using Nat.strong_induction_on generalizing α with | ind n ih =>
  subst hn
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  classical
  obtain hstab | hstab := ne_or_eq (s * t).mulStab 1
  · have image_coe_mul :
      ((s * t).image (↑) : Finset (α ⧸ stabilizer α (↑(s * t) : Set α))) =
        s.image (↑) * t.image (↑) :=
      image_mul (QuotientGroup.mk' _ : α →* α ⧸ stabilizer α (↑(s * t) : Set α))
    suffices hineq :
      #(s * t).mulStab *
          (#(s.image (↑) : Finset (α ⧸ stabilizer α (↑(s * t) : Set α))) +
              #(t.image (↑) : Finset (α ⧸ stabilizer α (↑(s * t) : Set α))) -  1) ≤
        #(s * t) by
      rw [mul_tsub, mul_one, mul_add, tsub_le_iff_left, card_mulStab_mul_card_image_coe',
        card_mulStab_mul_card_image_coe'] at hineq
      convert! hineq using 1
      exact add_comm _ _
    refine le_of_le_of_eq (mul_le_mul_right ?_ _) (card_mul_card_eq_mulStab_card_mul_coe s t).symm
    have := ih _ ?_ (s.image (↑) : Finset (α ⧸ stabilizer α (↑(s * t) : Set α))) (t.image (↑)) rfl
    · classical
      simpa only [← image_coe_mul, mulStab_image_coe_quotient (hs.mul ht), mul_one,
        tsub_le_iff_right, card_one] using this
    rw [← image_coe_mul, card_mul_card_eq_mulStab_card_mul_coe]
    exact
      add_lt_add_of_lt_of_le
        (lt_mul_left ((hs.mul ht).image _).card_pos <|
          Finset.one_lt_card.2 ((hs.mul ht).mulStab_nontrivial.2 hstab))
        card_image_le
  simp only [hstab, mul_one, card_one] at ih ⊢
  replace ih := fun s' t' h => @ih _ h α _ _ s' t' rfl
  obtain ⟨a, rfl⟩ | ⟨a, ha, b, hb, hab⟩ := hs.exists_eq_singleton_or_nontrivial
  · rw [card_singleton, card_singleton_mul, add_comm]
  have : b / a ∉ t.mulStab := by
    refine fun h => hab (Eq.symm (eq_of_div_eq_one ?_))
    replace h := subset_mulStab_mul_right hs h
    rw [hstab, mem_one] at h
    exact h
  simp only [mem_mulStab' ht, smul_eq_mul, Classical.not_forall, exists_prop] at this
  obtain ⟨c, hc, hbac⟩ := this
  set t' := (a / c) • t with ht'
  clear_value t'
  rw [← inv_smul_eq_iff] at ht'
  subst ht'
  rename' t' => t
  rw [mem_inv_smul_finset_iff, smul_eq_mul, div_mul_cancel] at hc
  rw [div_mul_comm, mem_inv_smul_finset_iff, smul_eq_mul, ← mul_assoc, div_mul_div_cancel',
    div_self', one_mul] at hbac
  rw [smul_finset_nonempty] at ht
  simp only [mul_smul_comm, mulStab_smul, card_smul_finset] at *
  have hst : (s ∩ t).Nonempty := ⟨_, mem_inter.2 ⟨ha, hc⟩⟩
  have hsts : s ∩ t ⊂ s :=
    ⟨inter_subset_left, not_subset.2 ⟨_, hb, fun h => hbac <| inter_subset_right h⟩⟩
  clear! a b
  set convergent : Set (Finset α) :=
    {C | C ⊆ s * t ∧ #(s ∩ t) + #((s ∪ t) * C.mulStab) ≤ #C + #C.mulStab}
  have convergent_nonempty : convergent.Nonempty := by
    refine ⟨s ∩ t * (s ∪ t), inter_mul_union_subset, (add_le_add_left (card_le_card <|
      subset_mul_left _ <| one_mem_mulStab.2 <| hst.mul <| hs.mono subset_union_left) _).trans <|
        ih (s ∩ t) (s ∪ t) ?_⟩
    exact add_lt_add_of_le_of_lt (card_le_card inter_mul_union_subset) (card_lt_card hsts)
  let C := argminOn (fun C : Finset α => #C.mulStab) _ convergent_nonempty
  set H := C.mulStab with hH
  obtain ⟨hCst, hCcard⟩ : C ∈ convergent := argminOn_mem _ _ _
  have hCmin (D : Finset α) (hDH : D.mulStab ⊂ H) : D ∉ convergent := fun hD ↦
    (card_lt_card hDH).not_ge <| argminOn_le (fun D : Finset α => #D.mulStab) _ hD
  clear_value C
  clear convergent_nonempty
  obtain rfl | hC := C.eq_empty_or_nonempty
  · simp [hst.ne_empty] at hCcard
  obtain hCstab | hCstab := eq_singleton_or_nontrivial (one_mem_mulStab.2 hC)
  · simp only [hCstab, card_singleton, card_mul_singleton, card_inter_add_card_union] at hCcard
    grw [hCcard, hCst]
  exfalso
  have : ¬s * t * H ⊆ s * t := by
    rw [mul_subset_left_iff (hs.mul ht), hstab, ← coe_subset, coe_one]
    exact hCstab.coe.not_subset_singleton
  simp_rw [mul_subset_iff_left, Classical.not_forall, mem_mul] at this
  obtain ⟨_, ⟨a, ha, b, hb, rfl⟩, hab⟩ := this
  set s₁ := s ∩ a • H with hs₁
  set s₂ := s ∩ b • H with hs₂
  set t₁ := t ∩ b • H with ht₁
  set t₂ := t ∩ a • H with ht₂
  have hs₁s : s₁ ⊆ s := inter_subset_left
  have hs₂s : s₂ ⊆ s := inter_subset_left
  have ht₁t : t₁ ⊆ t := inter_subset_left
  have ht₂t : t₂ ⊆ t := inter_subset_left
  have has₁ : a ∈ s₁ := mem_inter.mpr ⟨ha, mem_smul_finset.2 ⟨1, one_mem_mulStab.2 hC, mul_one _⟩⟩
  have hbt₁ : b ∈ t₁ := mem_inter.mpr ⟨hb, mem_smul_finset.2 ⟨1, one_mem_mulStab.2 hC, mul_one _⟩⟩
  have hs₁ne : s₁.Nonempty := ⟨_, has₁⟩
  have ht₁ne : t₁.Nonempty := ⟨_, hbt₁⟩
  set C₁ := C ∪ s₁ * t₁
  set C₂ := C ∪ s₂ * t₂
  set H₁ := (s₁ * t₁).mulStab with hH₁
  set H₂ := (s₂ * t₂).mulStab
  have hC₁st : C₁ ⊆ s * t := union_subset hCst (mul_subset_mul hs₁s ht₁t)
  have hC₂st : C₂ ⊆ s * t := union_subset hCst (mul_subset_mul hs₂s ht₂t)
  have hstabH₁ : s₁ * t₁ ⊆ (a * b) • H := by
    rw [hH, ← mulStab_mul_mulStab C, ← smul_mul_smul_comm]
    apply mul_subset_mul inter_subset_right inter_subset_right
  have hstabH₂ : s₂ * t₂ ⊆ (a * b) • H := by
    rw [hH, ← mulStab_mul_mulStab C, ← smul_mul_smul_comm, mul_comm s₂ t₂]
    apply mul_subset_mul inter_subset_right inter_subset_right
  have hCst₁ := disjoint_of_subset_right hstabH₁ (disjoint_smul_mulStab hCst hab)
  have hCst₂ := disjoint_of_subset_right hstabH₂ (disjoint_smul_mulStab hCst hab)
  have hst₁ : #(s₁ * t₁) + #s₁ < #(s * t) + #s :=
    product_card_lt hC hs₁s ht₁t hCst hCst₁
  have hst₂ : #(s₂ * t₂) + #s₂ < #(s * t) + #s :=
    product_card_lt hC hs₂s ht₂t hCst hCst₂
  have hC₁stab : C₁.mulStab = H₁ := mulStab_union hs₁ne ht₁ne hab hCst₁
  have hH₁H : H₁ ⊂ H := mulStab_mul_ssubset_mulStab hs₁ne ht₁ne hab
  have aux1₁ :=
    mul_aux1 (ih _ _ hst₁) hCcard
      (not_le.1 fun h => hCmin _ (hC₁stab.trans_ssubset hH₁H) ⟨hC₁st, h⟩) hC₁stab hCst₁
  obtain ht₂ | ht₂ne := t₂.eq_empty_or_nonempty
  · have aux₁_contr :=
      disjoint_mul_sub_card_le b (hs₁s has₁) (disjoint_iff_inter_eq_empty.2 ht₂) hH₁H.subset
    linarith [aux1₁, aux₁_contr, Int.natCast_nonneg #(t₁ * (s₁ * t₁).mulStab)]
  obtain hs₂ | hs₂ne := s₂.eq_empty_or_nonempty
  · have aux1₁_contr :
      (#C.mulStab : ℤ) - #(t₁ * (s₁ * t₁).mulStab) ≤
        #((s ∪ t) * C.mulStab) - #((s ∪ t) * (s₁ * t₁).mulStab) := by
      simpa [union_comm, mul_comm s₁ t₁] using
        disjoint_mul_sub_card_le a (ht₁t hbt₁) (disjoint_iff_inter_eq_empty.2 hs₂)
          (by rw [mul_comm]; exact hH₁H.subset)
    linarith [aux1₁, aux1₁_contr, Int.natCast_nonneg #(s₁ * (s₁ * t₁).mulStab)]
  have hC₂stab : C₂.mulStab = H₂ := mulStab_union hs₂ne ht₂ne (by rwa [mul_comm]) hCst₂
  have hH₂H : H₂ ⊂ H := mulStab_mul_ssubset_mulStab hs₂ne ht₂ne (by rwa [mul_comm])
  have aux1₂ :=
    mul_aux1 (ih _ _ hst₂) hCcard
      (not_le.1 fun h => hCmin _ (hC₂stab.trans_ssubset hH₂H) ⟨hC₂st, h⟩) hC₂stab hCst₂
  obtain habH | habH := eq_or_ne (a • H) (b • H)
  · rw [hH₁, hs₁, ht₁, ← habH, hH] at hH₁H
    refine aux1₁.not_ge ?_
    simp only [hs₁, ht₁, ← habH, inter_mul_sub_card_le (hs₁s has₁) hH₁H.subset, H]
  set S := a • H \ (s₁ ∪ t₂) with hS
  set T := b • H \ (s₂ ∪ t₁) with hT
  have hST : Disjoint S T :=
    (C.pairwiseDisjoint_smul_finset_mulStab (Set.mem_range_self _) (Set.mem_range_self _)
          habH).mono
      sdiff_le sdiff_le
  have hSst : S ⊆ a • H \ (s ∪ t) := by
    simp only [hS, hs₁, ht₂, ← union_inter_distrib_right, sdiff_inter_self_right, Subset.rfl]
  have hTst : T ⊆ b • H \ (s ∪ t) := by
    simp only [hT, hs₂, ht₁, ← union_inter_distrib_right, sdiff_inter_self_right, Subset.rfl]
  have hSTst : Disjoint (S ∪ T) (s ∪ t) := (subset_sdiff.1 hSst).2.sup_left (subset_sdiff.1 hTst).2
  have hstconv : s * t ∉ convergent := by
    apply hCmin (s * t)
    rw [hstab]
    refine (hC.mulStab_nontrivial.mp hCstab).symm.ssubset_of_subset ?_
    simp only [one_subset, one_mem_mulStab, hC]
  simp only [Set.mem_ofPred_eq, Subset.rfl, true_and, not_le, hstab, mul_one, card_one,
    convergent] at hstconv
  zify at hstconv
  have hSTcard : (#S : ℤ) + #T + #(s ∪ t) ≤ #((s ∪ t) * H) := by
    norm_cast
    conv_lhs => rw [← card_union_of_disjoint hST, ← card_union_of_disjoint hSTst, ← mul_one (s ∪ t)]
    refine card_le_card
      (union_subset (union_subset ?_ ?_) <| mul_subset_mul_left <| one_subset.2 hC.one_mem_mulStab)
    · exact hSst.trans (sdiff_subset.trans <| smul_finset_subset_smul <| mem_union_left _ ha)
    · exact hTst.trans (sdiff_subset.trans <| smul_finset_subset_smul <| mem_union_right _ hb)
  have hH₁ne : H₁.Nonempty := (hs₁ne.mul ht₁ne).mulStab
  have hH₂ne : H₂.Nonempty := (hs₂ne.mul ht₂ne).mulStab
  have aux2₁ : (#s₁ : ℤ) + #t₁ + #H₁ ≤ #H := by
    rw [← le_sub_iff_add_le']
    refine (Int.le_of_dvd ((sub_nonneg_of_le <| Nat.cast_le.2 <| card_le_card <|
      mul_subset_mul_left hH₁H.subset).trans_lt aux1₁) <| dvd_sub
        (dvd_sub (card_mulStab_dvd_card_mulStab (hs₁ne.mul ht₁ne) hH₁H.subset).natCast
          (card_mulStab_dvd_card_mul_mulStab _ _).natCast) <|
        (card_mulStab_dvd_card_mul_mulStab _ _).natCast).trans ?_
    rw [sub_sub]
    gcongr _ - (Nat.cast ?_ + Nat.cast ?_) <;> exact card_le_card_mul_right hH₁ne
  have aux2₂ : (#s₂ : ℤ) + #t₂ + #H₂ ≤ #H := by
    rw [← le_sub_iff_add_le']
    refine (Int.le_of_dvd ((sub_nonneg_of_le <| Nat.cast_le.2 <| card_le_card <|
      mul_subset_mul_left hH₂H.subset).trans_lt aux1₂) <| dvd_sub
        (dvd_sub (card_mulStab_dvd_card_mulStab (hs₂ne.mul ht₂ne) hH₂H.subset).natCast
          (card_mulStab_dvd_card_mul_mulStab _ _).natCast) <|
        (card_mulStab_dvd_card_mul_mulStab _ _).natCast).trans ?_
    rw [sub_sub]
    exact sub_le_sub_left (add_le_add (Nat.cast_le.2 <| card_le_card_mul_right hH₂ne) <|
      Nat.cast_le.2 <| card_le_card_mul_right hH₂ne) _
  have aux3₁ : (#S : ℤ) + #T + #s₁ + #t₁ - #H₁ < #H :=
    calc
      (#S : ℤ) + #T + #s₁ + #t₁ - #H₁
        < #S + #T + #(s ∪ t) + #(s ∩ t) - #(s * t) + #(s₁ * t₁) := by
        have ih₁ :=
          (add_le_add (card_le_card_mul_right hH₁ne) <| card_le_card_mul_right hH₁ne).trans
            (ih _ _ hst₁)
        zify at ih₁
        linarith [hstconv, ih₁]
      _ ≤ #((s ∪ t) * H) + #(s ∩ t) - #C := by
        suffices (#C : ℤ) + #(s₁ * t₁) ≤ #(s * t) by linarith [this, hSTcard]
        · norm_cast
          simpa only [← card_union_of_disjoint hCst₁] using card_le_card hC₁st
      _ ≤ #H := by
        simpa only [sub_le_iff_le_add, ← Int.natCast_add, Int.ofNat_le, add_comm _ #C,
          add_comm _ #(s ∩ t)] using hCcard
  have aux3₂ : (#S : ℤ) + #T + #s₂ + #t₂ - #H₂ < #H :=
    calc
      (#S : ℤ) + #T + #s₂ + #t₂ - #H₂
       < #S + #T + #(s ∪ t) + #(s ∩ t) - #(s * t) + #(s₂ * t₂) := by
        have ih₂ :=
          (add_le_add (card_le_card_mul_right hH₂ne) <| card_le_card_mul_right hH₂ne).trans
            (ih _ _ hst₂)
        zify at hstconv ih₂
        linarith [ih₂]
      _ ≤ #((s ∪ t) * H) + #(s ∩ t) - #C := by
        suffices (#C : ℤ) + #(s₂ * t₂) ≤ #(s * t) by linarith [this, hSTcard]
        · norm_cast
          simpa only [← card_union_of_disjoint hCst₂] using card_le_card hC₂st
      _ ≤ #H := by
        simpa only [sub_le_iff_le_add, ← Int.natCast_add, Int.ofNat_le, add_comm _ #C,
          add_comm _ #(s ∩ t)] using hCcard
  have aux4₁ : #H ≤ #S + (#s₁ + #t₂) := by
    grw [← card_smul_finset a H, card_le_card_sdiff_add_card, card_union_le]
  have aux4₂ : #H ≤ #T + (#s₂ + #t₁) := by
    grw [← card_smul_finset b H, card_le_card_sdiff_add_card, card_union_le]
  linarith [aux2₁, aux2₂, aux3₁, aux3₂, aux4₁, aux4₂]
end Finset

namespace MetaMathlibExt

@[expose] public section

open scoped Pointwise

private def cosetBlock (d n r : ℕ) : Finset (ZMod (d * n)) :=
  ((Finset.range r) ×ˢ (Finset.range d)).image fun ij =>
    ((ij.1 + ij.2 * n : ℕ) : ZMod (d * n))

private lemma card_cosetBlock_le (d n r : ℕ) :
    (cosetBlock d n r).card ≤ r * d := by
  exact (Finset.card_image_le).trans_eq (by simp)

private lemma card_cosetBlock (d n r : ℕ) (hr : r ≤ n) :
    (cosetBlock d n r).card = r * d := by
  unfold cosetBlock
  rw [Finset.card_image_of_injOn ?_]
  · simp only [Finset.card_product, Finset.card_range]
  · intro a ha b hb hab
    have ha : a.1 < r ∧ a.2 < d :=
      ⟨Finset.mem_range.mp (Finset.mem_product.mp ha).1,
        Finset.mem_range.mp (Finset.mem_product.mp ha).2⟩
    have hb : b.1 < r ∧ b.2 < d :=
      ⟨Finset.mem_range.mp (Finset.mem_product.mp hb).1,
        Finset.mem_range.mp (Finset.mem_product.mp hb).2⟩
    have hlt (i j : ℕ) (hi : i < r) (hj : j < d) : i + j * n < d * n := by
      have hi' : i < n := hi.trans_le hr
      have hj' : j + 1 ≤ d := hj
      have hm := Nat.mul_le_mul_right n hj'
      rw [Nat.add_mul, Nat.one_mul] at hm
      omega
    have he := CharP.natCast_injOn_Iio (ZMod (d * n)) (d * n)
      (hlt a.1 a.2 ha.1 ha.2) (hlt b.1 b.2 hb.1 hb.2) hab
    have han : a.1 < n := ha.1.trans_le hr
    have hbn : b.1 < n := hb.1.trans_le hr
    have ha_mod : (a.1 + a.2 * n) % n = a.1 := by simp [Nat.mod_eq_of_lt han]
    have hb_mod : (b.1 + b.2 * n) % n = b.1 := by simp [Nat.mod_eq_of_lt hbn]
    have hfirst : a.1 = b.1 := by rw [← ha_mod, ← hb_mod, he]
    have hprod : a.2 * n = b.2 * n := by omega
    exact Prod.ext hfirst (Nat.eq_of_mul_eq_mul_right (by omega) hprod)

private lemma cosetBlock_add_subset (d n r s : ℕ) (hd : 0 < d) :
    cosetBlock d n r + cosetBlock d n s ⊆ cosetBlock d n (r + s - 1) := by
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hx
  obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨⟨i', j'⟩, hij', rfl⟩ := Finset.mem_image.mp hb
  simp only [Finset.mem_product, Finset.mem_range] at hij hij'
  refine Finset.mem_image.mpr ⟨(i + i', (j + j') % d), ?_, ?_⟩
  · simp only [Finset.mem_product, Finset.mem_range]
    exact ⟨by omega, Nat.mod_lt _ hd⟩
  · have hzero : (((j + j') / d * (d * n) : ℕ) : ZMod (d * n)) = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_self, mul_zero]
    have he : i + j * n + (i' + j' * n) =
        i + i' + (j + j') % d * n + (j + j') / d * (d * n) := by
      calc
        i + j * n + (i' + j' * n) = i + i' + (j + j') * n := by ring
        _ = i + i' + ((j + j') % d + (j + j') / d * d) * n := by
          rw [Nat.mul_comm ((j + j') / d) d, Nat.mod_add_div]
        _ = _ := by ring
    change ((i + i' + (j + j') % d * n : ℕ) : ZMod (d * n)) =
      (i + j * n : ℕ) + (i' + j' * n : ℕ)
    symm
    rw [← Nat.cast_add, he, Nat.cast_add, hzero, add_zero]

private lemma nsmul_cosetBlock_subset (d n q h : ℕ) (hd : 0 < d) (hq : 1 ≤ q) :
    h • cosetBlock d n q ⊆ cosetBlock d n (h * (q - 1) + 1) := by
  induction h with
  | zero =>
    rw [zero_nsmul, zero_mul, zero_add, ← Finset.singleton_zero]
    apply Finset.singleton_subset_iff.mpr
    exact Finset.mem_image.mpr ⟨(0, 0), by simp [hd], by simp⟩
  | succ h ih =>
    rw [succ_nsmul]
    have he : h * (q - 1) + 1 + q - 1 = (h + 1) * (q - 1) + 1 := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    exact (Finset.add_subset_add ih (Finset.Subset.refl _)).trans
      (he ▸ cosetBlock_add_subset d n (h * (q - 1) + 1) q hd)

private lemma exists_card_nsmul_card_le (m k h d : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m)
    (hd : 0 < d) (hdm : d ∣ m) :
    ∃ A : Finset (ZMod m), A.card = k ∧
      (h • A).card ≤ (h * ((k + d - 1) / d) - h + 1) * d := by
  obtain ⟨n, rfl⟩ := hdm
  let q := (k + d - 1) / d
  have hq : 1 ≤ q := (Nat.le_div_iff_mul_le hd).mpr (by simp; omega)
  have hqn : q ≤ n := by
    apply (Nat.div_le_iff_le_mul hd).mpr
    simpa only [Nat.mul_comm n d] using Nat.sub_le_sub_right
      (Nat.add_le_add_right hkm d) 1
  have hround : k ≤ q * d := by
    have he := Nat.mod_add_div (k + d - 1) d
    have hlt := Nat.mod_lt (k + d - 1) hd
    have he' : (k + d - 1) % d + q * d = k + d - 1 := by
      simpa only [q, Nat.mul_comm d] using he
    omega
  obtain ⟨A, hA, hcard⟩ := Finset.exists_subset_card_eq (s := cosetBlock d n q) (n := k)
    (by rw [card_cosetBlock d n q hqn]; exact hround)
  refine ⟨A, hcard, ?_⟩
  have hs := (Finset.nsmul_subset_nsmul_left (n := h) hA).trans
    (nsmul_cosetBlock_subset d n q h hd hq)
  have he : h * (q - 1) + 1 = h * q - h + 1 := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  exact (Finset.card_le_card hs).trans ((card_cosetBlock_le d n _).trans_eq (by rw [he]))

private lemma minimum_nsmul_card_le (m k h : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) :
    sInf ((fun A : Finset (ZMod m) => (h • A).card) '' {A | A.card = k}) ≤
      sInf ((fun d => (h * ((k + d - 1) / d) - h + 1) * d) '' (m.divisors : Set ℕ)) := by
  have hm : m ≠ 0 := by omega
  have hne : ((fun d => (h * ((k + d - 1) / d) - h + 1) * d) ''
      (m.divisors : Set ℕ)).Nonempty :=
    ⟨_, Set.mem_image_of_mem _ (Nat.mem_divisors_self m hm)⟩
  obtain ⟨d, hd, he⟩ := Nat.sInf_mem hne
  have hd' := Nat.mem_divisors.mp hd
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd'.1 (by omega)
  obtain ⟨A, hcard, hbound⟩ := exists_card_nsmul_card_le m k h d hk hkm hdpos hd'.1
  exact (Nat.sInf_le (Set.mem_image_of_mem _ hcard)).trans (hbound.trans_eq he)

open Finset

private lemma nsmul_stabilizer {G : Type*} [AddCommGroup G] [DecidableEq G]
    (C : Finset G) (h : ℕ) (hh : 1 ≤ h) : h • C.addStab = C.addStab := by
  induction h, hh using Nat.le_induction with
  | base => exact one_nsmul _
  | succ h _ ih => rw [succ_nsmul, ih, addStab_add_addStab]
private lemma exists_divisor_formula_le_card (m k h : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) (hh : 1 ≤ h)
    (A : Finset (ZMod m)) (hcard : A.card = k) :
    ∃ d ∈ m.divisors, (h * ((k + d - 1) / d) - h + 1) * d ≤ (h • A).card := by
  let : NeZero m := ⟨by omega⟩
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  let H := (h • A).addStab
  let d := H.card
  let B := A + H
  have hH : H.Nonempty := hA.nsmul.addStab
  have hd : 0 < d := hH.card_pos
  have hB : B.Nonempty := hA.add hH
  have hprod : h • B = h • A := by
    rw [nsmul_add, nsmul_stabilizer _ h hh, add_addStab]
  let S := AddAction.stabilizer (ZMod m) (h • A : Set (ZMod m))
  have hS : Nat.card S = d := by
    unfold S
    rw [← coe_nsmul]
    rw [← SetLike.coe_sort_coe, ← coe_addStab (s := h • A) hA.nsmul]
    simp [d, H]
  have hdm : d ∣ m := by
    have hc := AddSubgroup.card_addSubgroup_dvd_card S
    simpa only [hS, Nat.card_eq_fintype_card, ZMod.card] using hc
  have hbound (j : ℕ) (hj : 1 ≤ j) (hjh : j ≤ h) :
      j * B.card ≤ (j • B).card + (j - 1) * d := by
    induction j, hj using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      have ih' := ih (by omega)
      have hsub : ((j + 1) • B).addStab ⊆ H := by
        have hs : ((j + 1) • B).addStab ⊆
            ((j + 1) • B + (h - (j + 1)) • B).addStab :=
          subset_addStab_add_left hB.nsmul
        rwa [← add_nsmul, Nat.add_sub_of_le hjh, hprod] at hs
      have hJ : (j • B + B).addStab.Nonempty := (hB.nsmul.add hB).addStab
      have hK : (j • B).card + B.card ≤
          (j • B + B).card + (j • B + B).addStab.card :=
        (add_le_add (card_le_card_add_right hJ) (card_le_card_add_right hJ)).trans
          (add_kneser (j • B) B)
      rw [← succ_nsmul] at hK
      have hJcard : ((j + 1) • B).addStab.card ≤ d := card_le_card hsub
      have hjmul : j * d = (j - 1) * d + d := by
        calc
          j * d = (j - 1 + 1) * d := by rw [Nat.sub_add_cancel hj]
          _ = (j - 1) * d + d := by ring
      rw [Nat.succ_mul, Nat.add_sub_cancel]
      omega
  have hBd : d ∣ B.card := card_addStab_dvd_card_add_addStab A (h • A)
  have hkB : k ≤ B.card := hcard ▸ card_le_card_add_right hH
  have hceil : ((k + d - 1) / d) * d ≤ B.card := by
    obtain ⟨q, hq⟩ := hBd
    have hq' : (k + d - 1) / d ≤ q := by
      apply (Nat.div_le_iff_le_mul hd).mpr
      rw [Nat.mul_comm q d]
      omega
    exact (Nat.mul_le_mul_right d hq').trans_eq (by simpa [Nat.mul_comm] using hq.symm)
  have hb := hbound h hh le_rfl
  refine ⟨d, Nat.mem_divisors.mpr ⟨hdm, by omega⟩, ?_⟩
  have hc := Nat.mul_le_mul_left h hceil
  rw [hprod] at hb
  let q := (k + d - 1) / d
  have hq : 1 ≤ q := (Nat.le_div_iff_mul_le hd).mpr (by simp; omega)
  have hqd : q * d = (q - 1) * d + d := by
    calc
      q * d = (q - 1 + 1) * d := by rw [Nat.sub_add_cancel hq]
      _ = (q - 1) * d + d := by ring
  have hhd : h * d = (h - 1) * d + d := by
    calc
      h * d = (h - 1 + 1) * d := by rw [Nat.sub_add_cancel hh]
      _ = (h - 1) * d + d := by ring
  have heq : h * (q * d) = h * ((q - 1) * d) + h * d := by rw [hqd, Nat.mul_add]
  have hfmt : (h * q - h + 1) * d = h * ((q - 1) * d) + d := by
    rw [← Nat.mul_sub_one, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  have hc' : h * (q * d) ≤ (h • A).card + (h - 1) * d := hc.trans hb
  rw [heq, hhd] at hc'
  change (h * q - h + 1) * d ≤ (h • A).card
  rw [hfmt]
  omega

/-- **Plagne's theorem on the smallest iterated sumsets in cyclic groups.** Let $m$, $k$ and $h$
be natural numbers with $1 \le k \le m$ and $h \ge 1$. For a subset $A$ of
$\mathbb{Z}_m = \mathbb{Z}/m\mathbb{Z}$ let $hA = \{a_1 + \dots + a_h : a_1, \dots, a_h \in A\}$
be its $h$-fold sumset. Then the minimum of $|hA|$ over all $k$-element subsets
$A \subseteq \mathbb{Z}_m$ is
$$\min\{(h \lceil k/d \rceil - h + 1)\, d : d \text{ a positive divisor of } m\}.$$

Source: Jagannath Bhanja, *Sumsets with a Minimum Number of Distinct Terms*, INTEGERS 25 (2025),
Article A12, Theorem 6 (Plagne) (`integers-2025-A12-thm-6`). -/
public theorem plagne_min_nsmul_card (m k h : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m)
    (hh : 1 ≤ h) :
    sInf ((fun A : Finset (ZMod m) => (h • A).card) '' {A | A.card = k}) =
      sInf ((fun d => (h * ((k + d - 1) / d) - h + 1) * d) '' (m.divisors : Set ℕ))
    := by
  apply Nat.le_antisymm (minimum_nsmul_card_le m k h hk hkm)
  obtain ⟨A, hcard, -⟩ := exists_card_nsmul_card_le m k h m hk hkm (by omega) dvd_rfl
  have hne : ((fun A : Finset (ZMod m) => (h • A).card) ''
      {A | A.card = k}).Nonempty := ⟨_, Set.mem_image_of_mem _ hcard⟩
  obtain ⟨B, hB, he⟩ := Nat.sInf_mem hne
  change B.card = k at hB
  obtain ⟨d, hd, hbound⟩ := exists_divisor_formula_le_card m k h hk hkm hh B hB
  exact (Nat.sInf_le (Set.mem_image_of_mem
    (fun d => (h * ((k + d - 1) / d) - h + 1) * d) hd)).trans (hbound.trans_eq he)

end

end MetaMathlibExt
