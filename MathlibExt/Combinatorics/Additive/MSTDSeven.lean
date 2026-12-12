/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.IrrationalStepProgressions
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Combinatorics.Additive.Energy
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Seven-element sets are not sum-dominant

A finite set of real numbers is an MSTD set when it has more sums than differences. This file
proves that no set of seven real numbers, and so no set of seven integers, is an MSTD set.

The proof follows Thai Duong Do and Van Thien Nguyen, *An elementary proof that sets of
cardinality seven are not sum-dominant*, arXiv:2609.36415v1, which adapts the method of
P. V. Hegarty, *Some explicit constructions of sets with more sums than differences*, Acta
Arithmetica 130 (2007), 61–77, Section 2. Adjoining a point to a symmetric six-element set never
gives more sums than differences (Proposition 3.2). Otherwise no sum has more than five ordered
representations, and the sum and difference forms of the additive energy
(`Finset.addEnergy_eq_sum_sq'`) bound the repeated positive differences; the three largest
positive differences then give a contradiction (Proposition 4.1).

## Main results

* `MetaMathlibExt.not_isMSTDSet_insert_negSymmetric_six`
* `MetaMathlibExt.not_isMSTDSet_of_card_eq_seven`
* `MetaMathlibExt.not_isMSTDSet_int_of_card_eq_seven`
-/

namespace MetaMathlibExt

open scoped Pointwise
open Finset

private noncomputable def positiveDifferences (A : Finset ℝ) : Finset ℝ := (A - A).filter (0 < ·)

private theorem mem_image_neg_positiveDifferences {A : Finset ℝ} {x : ℝ} :
    x ∈ (positiveDifferences A).image Neg.neg ↔ -x ∈ positiveDifferences A := by
  simp [mem_image, neg_eq_iff_eq_neg]

private theorem sub_self_eq_insert (A : Finset ℝ) (hA : A.Nonempty) :
    A - A = insert 0 (positiveDifferences A ∪ (positiveDifferences A).image Neg.neg) := by
  ext x
  simp only [mem_insert, mem_union, mem_image_neg_positiveDifferences]
  simp only [positiveDifferences, mem_filter]
  constructor
  · intro hx
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · refine Or.inr (Or.inr ⟨?_, neg_pos.mpr hlt⟩)
      rcases mem_sub.mp hx with ⟨a, ha, b, hb, rfl⟩
      exact mem_sub.mpr ⟨b, hb, a, ha, (neg_sub a b).symm⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨hx, hgt⟩)
  · rintro (rfl | ⟨hx, -⟩ | ⟨hx, -⟩)
    · obtain ⟨a, ha⟩ := hA
      exact mem_sub.mpr ⟨a, ha, a, ha, sub_self a⟩
    · exact hx
    · rcases mem_sub.mp hx with ⟨a, ha, b, hb, h⟩
      exact mem_sub.mpr ⟨b, hb, a, ha, by linarith⟩

private theorem disjoint_positiveDifferences_image_neg (A : Finset ℝ) :
    Disjoint (positiveDifferences A) ((positiveDifferences A).image Neg.neg) :=
  Finset.disjoint_left.mpr fun x hx hy => by
    have h₁ := (mem_filter.mp hx).2
    have h₂ := (mem_filter.mp (mem_image_neg_positiveDifferences.mp hy)).2
    linarith

private theorem zero_notMem_positiveDifferences_union (A : Finset ℝ) :
    (0 : ℝ) ∉ positiveDifferences A ∪ (positiveDifferences A).image Neg.neg := by
  simp [positiveDifferences]

private theorem card_sub_eq (A : Finset ℝ) (hA : A.Nonempty) :
    (A - A).card = 2 * (positiveDifferences A).card + 1 := by
  rw [sub_self_eq_insert A hA, card_insert_of_notMem (zero_notMem_positiveDifferences_union A),
    card_union_of_disjoint (disjoint_positiveDifferences_image_neg A),
    card_image_of_injective _ neg_injective]
  omega

-- In a centered symmetric set, dominance after adjoining x requires every mixed sum to be old.
private theorem add_mem_add_of_isMSTDSet_insert {B : Finset ℝ} {x : ℝ}
    (hB : ∀ b ∈ B, -b ∈ B) (hA : IsMSTDSet (insert x B)) :
    (∀ b ∈ B, x + b ∈ B + B) ∧ x + x ∉ B + B := by
  classical
  let T := B + B
  let U := (B.image fun b => x + b) \ T
  let V := U.image Neg.neg
  let A := insert x B
  have hT : T ⊆ A - A := by
    intro t ht
    rcases mem_add.mp ht with ⟨b, hb, c, hc, rfl⟩
    exact mem_sub.mpr ⟨b, mem_insert_of_mem hb, -c, mem_insert_of_mem (hB c hc), by simp⟩
  have hU : U ⊆ A - A := by
    intro t ht
    rcases mem_image.mp (mem_sdiff.mp ht).1 with ⟨b, hb, rfl⟩
    exact mem_sub.mpr ⟨x, mem_insert_self x B, -b, mem_insert_of_mem (hB b hb), by simp⟩
  have hV : V ⊆ A - A := by
    intro t ht
    rcases mem_image.mp ht with ⟨u, hu, rfl⟩
    rcases mem_sub.mp (hU hu) with ⟨a, ha, b, hb, rfl⟩
    exact mem_sub.mpr ⟨b, hb, a, ha, (neg_sub a b).symm⟩
  have hsum : A + A ⊆ insert (x + x) (T ∪ U) := by
    intro t ht
    rcases mem_add.mp ht with ⟨a, ha, b, hb, rfl⟩
    simp only [A, mem_insert] at ha hb
    have hmix (c : ℝ) (hc : c ∈ B) : x + c ∈ T ∪ U := by
      by_cases h : x + c ∈ T
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_image_of_mem _ hc, h⟩)
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (hmix _ hb)
    · exact mem_insert_of_mem ((add_comm b a) ▸ hmix _ ha)
    · exact mem_insert_of_mem (mem_union_left _ (mem_add.mpr ⟨_, ha, _, hb, rfl⟩))
  have hx : x + x ∉ T := by
    intro h
    have hab : A + A ⊆ A - A := fun t ht => by
      rcases mem_insert.mp (hsum ht) with rfl | htu
      · exact hT h
      · exact union_subset hT hU htu
    exact (not_lt_of_ge (card_le_card hab)) hA
  have hTU : Disjoint T U := Finset.disjoint_left.mpr fun _ ht hu => (mem_sdiff.mp hu).2 ht
  have hTV : Disjoint T V := Finset.disjoint_left.mpr fun t ht hv => by
    rcases mem_image.mp hv with ⟨u, hu, rfl⟩
    rcases mem_add.mp ht with ⟨b, hb, c, hc, hsum⟩
    have hmem : u ∈ T := mem_add.mpr ⟨-b, hB b hb, -c, hB c hc, by linarith⟩
    exact (mem_sdiff.mp hu).2 hmem
  have hUV : Disjoint U V := Finset.disjoint_left.mpr fun t ht hv => by
    rcases mem_image.mp hv with ⟨u, hu, rfl⟩
    rcases mem_image.mp (mem_sdiff.mp ht).1 with ⟨b, hb, heq⟩
    rcases mem_image.mp (mem_sdiff.mp hu).1 with ⟨c, hc, rfl⟩
    exact hx (mem_add.mpr ⟨-b, hB b hb, -c, hB c hc, by linarith⟩)
  have hVcard : V.card = U.card :=
    card_image_of_injective _ (neg_injective : Function.Injective (Neg.neg : ℝ → ℝ))
  have hDs : (T ∪ U ∪ V).card ≤ (A - A).card := card_le_card (union_subset (union_subset hT hU) hV)
  have hTUV : Disjoint (T ∪ U) V := Finset.disjoint_left.mpr fun _ hz hv => by
    rcases mem_union.mp hz with ht | hu
    · exact Finset.disjoint_left.mp hTV ht hv
    · exact Finset.disjoint_left.mp hUV hu hv
  rw [card_union_of_disjoint hTUV, card_union_of_disjoint hTU, hVcard] at hDs
  have hSs := (card_le_card hsum).trans (card_insert_le (x + x) (T ∪ U))
  rw [card_union_of_disjoint hTU] at hSs
  change (A - A).card < (A + A).card at hA
  have hz : U.card = 0 := by omega
  have hempty : U = ∅ := card_eq_zero.mp hz
  refine ⟨fun b hb => ?_, hx⟩
  by_contra h
  have hmem : x + b ∈ U := mem_sdiff.mpr ⟨mem_image_of_mem _ hb, h⟩
  simp [hempty] at hmem

/-- If every element is a sum of two elements of the same set, but zero is not such a sum,
then at least three of its elements are positive (Do–Nguyen, Lemma 3.1). -/
private theorem three_le_card_pos_of_subset_add {C : Finset ℝ} (hne : C.Nonempty)
    (hC : C ⊆ C + C) (h0 : (0 : ℝ) ∉ C + C) :
    3 ≤ (C.filter (0 < ·)).card := by
  classical
  have hC0 : (0 : ℝ) ∉ C := fun h => h0 (mem_add.mpr ⟨0, h, 0, h, by simp⟩)
  let P := C.filter (0 < ·)
  change 3 ≤ P.card
  by_contra! hsmall
  have hP : P.Nonempty := by
    by_contra h
    have hnonpos (x : ℝ) (hx : x ∈ C) : x ≤ 0 := by
      by_contra! hp
      exact h ⟨x, mem_filter.mpr ⟨hx, hp⟩⟩
    let q := C.max' hne
    have hq := C.max'_mem hne
    have hqneg : q < 0 := lt_of_le_of_ne (hnonpos q hq) (fun h => hC0 (h ▸ hq))
    obtain ⟨a, ha, b, hb, hab⟩ := mem_add.mp (hC hq)
    have hqa : a ≤ q := C.le_max' a ha
    have hqb : b ≤ q := C.le_max' b hb
    linarith
  let p := P.min' hP
  let q := P.max' hP
  have hp := P.min'_mem hP
  have hq := P.max'_mem hP
  have hp0 : 0 < p := (mem_filter.mp hp).2
  have hq0 : 0 < q := (mem_filter.mp hq).2
  have hclass (a : ℝ) (ha : a ∈ C) (ha0 : 0 < a) : a = p ∨ a = q := by
    by_contra! h
    have hap : a ∈ P := mem_filter.mpr ⟨ha, ha0⟩
    have hl : p ≤ a := P.min'_le a hap
    have hu : a ≤ q := P.le_max' a hap
    have hpq : p ≠ q := ne_of_lt ((lt_of_le_of_ne hl (Ne.symm h.1)).trans_le hu)
    have hsub : ({p, q, a} : Finset ℝ) ⊆ P := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact hp
      · exact hq
      · exact hap
    have hcard : ({p, q, a} : Finset ℝ).card = 3 :=
      card_eq_three.mpr ⟨p, q, a, hpq, Ne.symm h.1, Ne.symm h.2, rfl⟩
    have H := card_le_card hsub
    omega
  have hle (a : ℝ) (ha : a ∈ C) : a ≤ q := by
    by_cases ha0 : 0 < a
    · exact P.le_max' a (mem_filter.mpr ⟨ha, ha0⟩)
    · linarith
  have hnotzero (a : ℝ) (ha : a ∈ C) : a ≠ 0 := fun h => hC0 (h ▸ ha)
  have heq : q = p + p := by
    obtain ⟨a, ha, b, hb, hab⟩ := mem_add.mp (hC (mem_filter.mp hq).1)
    change a + b = q at hab
    have ha_lt : a < q := lt_of_le_of_ne (hle a ha) (fun h => hnotzero b hb (by linarith))
    have hb_lt : b < q := lt_of_le_of_ne (hle b hb) (fun h => hnotzero a ha (by linarith))
    have ha_eq := (hclass a ha (by linarith)).resolve_right (ne_of_lt ha_lt)
    have hb_eq := (hclass b hb (by linarith)).resolve_right (ne_of_lt hb_lt)
    linarith
  obtain ⟨a, ha, b, hb, hab⟩ := mem_add.mp (hC (mem_filter.mp hp).1)
  change a + b = p at hab
  have hopp : -p ∈ C := by
    by_cases ha0 : 0 < a
    · rcases hclass a ha ha0 with h | h
      · exact (hnotzero b hb (by linarith)).elim
      · exact (show b = -p by linarith) ▸ hb
    · have hb0 : 0 < b := by linarith
      rcases hclass b hb hb0 with h | h
      · exact (hnotzero a ha (by linarith)).elim
      · exact (show a = -p by linarith) ▸ ha
  exact h0 (mem_add.mpr ⟨p, (mem_filter.mp hp).1, -p, hopp, by simp⟩)

private theorem three_le_card_neg_of_subset_add {C : Finset ℝ} (hne : C.Nonempty)
    (hC : C ⊆ C + C) (h0 : (0 : ℝ) ∉ C + C) :
    3 ≤ (C.filter (· < 0)).card := by
  classical
  let D := C.image Neg.neg
  have hd : D.Nonempty := hne.image _
  have hs : D ⊆ D + D := by
    intro d hdmem
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hdmem
    obtain ⟨b, hb, c, hc, h⟩ := mem_add.mp (hC ha)
    exact mem_add.mpr ⟨-b, mem_image_of_mem _ hb, -c, mem_image_of_mem _ hc, by linarith⟩
  have hz : (0 : ℝ) ∉ D + D := by
    intro hx
    rcases mem_add.mp hx with ⟨a, ha, b, hb, hab⟩
    obtain ⟨a', ha', rfl⟩ := mem_image.mp ha
    obtain ⟨b', hb', rfl⟩ := mem_image.mp hb
    exact h0 (mem_add.mpr ⟨a', ha', b', hb', by linarith⟩)
  have hfilter : D.filter (0 < ·) = (C.filter (· < 0)).image Neg.neg := by
    ext y
    simp only [D, mem_filter, mem_image]
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hy⟩
      exact ⟨z, ⟨hz, by linarith⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, by linarith⟩
  have hb := three_le_card_pos_of_subset_add hd hs hz
  simpa only [hfilter, card_image_of_injective _ neg_injective] using hb

-- For a six-point set with no opposite pair, the positive and negative elements
-- must each occur in a triple. Reflection across -t/2 pairs the two triples.
private theorem not_subset_add_of_shifted_symmetry {C : Finset ℝ} {t : ℝ}
    (hcard : C.card = 6) (ht : 0 < t) (hsym : ∀ b ∈ C, -t - b ∈ C)
    (h0 : (0 : ℝ) ∉ C + C) (hC : C ⊆ C + C) : False := by
  classical
  have hne : C.Nonempty := card_pos.mp (by omega)
  have hC0 : (0 : ℝ) ∉ C := fun h => h0 (mem_add.mpr ⟨0, h, 0, h, by simp⟩)
  have hno (z : ℝ) (hz : z ∈ C) (hnz : -z ∈ C) : False :=
    h0 (mem_add.mpr ⟨z, hz, -z, hnz, by simp⟩)
  let P := C.filter (0 < ·)
  let N := C.filter (· < 0)
  have hp₃ : 3 ≤ P.card := three_le_card_pos_of_subset_add hne hC h0
  have hn₃ : 3 ≤ N.card := three_le_card_neg_of_subset_add hne hC h0
  have hdisj : Disjoint P N := Finset.disjoint_left.mpr fun a ha hb => by
    have hpa := (mem_filter.mp ha).2
    have hna := (mem_filter.mp hb).2
    linarith
  have hunion : P ∪ N = C := by
    ext z
    simp only [P, N, mem_union, mem_filter]
    constructor
    · exact fun h => h.elim And.left And.left
    · intro hz
      have hz0 : z ≠ 0 := fun h => hC0 (h ▸ hz)
      rcases lt_or_gt_of_ne hz0 with h | h
      · exact Or.inr ⟨hz, h⟩
      · exact Or.inl ⟨hz, h⟩
  have hsize : P.card + N.card = 6 := by rw [← card_union_of_disjoint hdisj, hunion, hcard]
  have hpCard : P.card = 3 := by omega
  have hnCard : N.card = 3 := by omega
  let e := P.orderEmbOfFin hpCard
  let p := e (0 : Fin 3)
  let q := e (1 : Fin 3)
  let r := e (2 : Fin 3)
  have hp := P.orderEmbOfFin_mem hpCard 0
  have hq := P.orderEmbOfFin_mem hpCard 1
  have hr := P.orderEmbOfFin_mem hpCard 2
  change p ∈ P at hp
  change q ∈ P at hq
  change r ∈ P at hr
  have hp0 : 0 < p := (mem_filter.mp hp).2
  have hpq : p < q := e.strictMono (by decide : (0 : Fin 3) < 1)
  have hqr : q < r := e.strictMono (by decide : (1 : Fin 3) < 2)
  have hpos (z : ℝ) (hz : z ∈ P) : z = p ∨ z = q ∨ z = r := by
    have himage : univ.image e = P := image_orderEmbOfFin_univ _ _
    rw [← himage] at hz
    obtain ⟨i, -, rfl⟩ := mem_image.mp hz
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have him : P.image (fun z => -t - z) = N := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
      have hy0 := (mem_filter.mp hy).2
      exact mem_filter.mpr ⟨hsym y (mem_filter.mp hy).1, by linarith⟩
    · rw [card_image_of_injective _ (fun a b h => by linarith), hpCard, hnCard]
  have hneg (z : ℝ) (hz : z ∈ N) : z = -t - p ∨ z = -t - q ∨ z = -t - r := by
    rw [← him] at hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    rcases hpos y hy with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have hbound (z : ℝ) (hz : z ∈ C) : -t - r ≤ z ∧ z ≤ r := by
    have hz' := mem_union.mp (hunion.symm ▸ hz)
    rcases hz' with h | h
    · rcases hpos z h with h | h | h <;> constructor <;> linarith
    · rcases hneg z h with h | h | h <;> constructor <;> linarith
  have hnotzero (z : ℝ) (hz : z ∈ C) : z ≠ 0 := fun h => hC0 (h ▸ hz)
  have htop : r = p + p ∨ r = p + q ∨ r = q + q := by
    obtain ⟨a, ha, b, hb, hab⟩ := mem_add.mp (hC (mem_filter.mp hr).1)
    have ha_lt : a < r := lt_of_le_of_ne (hbound a ha).2 (fun h => hnotzero b hb (by linarith))
    have hb_lt : b < r := lt_of_le_of_ne (hbound b hb).2 (fun h => hnotzero a ha (by linarith))
    have hc (z : ℝ) (hz : z ∈ C) (hz₀ : 0 < z) (hzr : z < r) : z = p ∨ z = q := by
      rcases hpos z (mem_filter.mpr ⟨hz, hz₀⟩) with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · linarith
    rcases hc a ha (by linarith) ha_lt with h₁ | h₁ <;>
      rcases hc b hb (by linarith) hb_lt with h₂ | h₂
    · left; linarith
    · right; left; linarith
    · right; left; linarith
    · right; right; linarith
  have hrneg := hsym r (mem_filter.mp hr).1
  have hbottom : r - t = p + p ∨ r - t = p + q ∨ r - t = q + q := by
    obtain ⟨a, ha, b, hb, hab⟩ := mem_add.mp (hC hrneg)
    have ha_lt : -t - r < a := lt_of_le_of_ne (hbound a ha).1 (fun h => hnotzero b hb (by linarith))
    have hb_lt : -t - r < b := lt_of_le_of_ne (hbound b hb).1 (fun h => hnotzero a ha (by linarith))
    have hc (z : ℝ) (hz : z ∈ C) (hz₀ : z < 0) (hzr : -t - r < z) :
        z = -t - p ∨ z = -t - q := by
      rcases hneg z (mem_filter.mpr ⟨hz, hz₀⟩) with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · linarith
    rcases hc a ha (by linarith) ha_lt with h₁ | h₁ <;>
      rcases hc b hb (by linarith) hb_lt with h₂ | h₂
    · left; linarith
    · right; left; linarith
    · right; left; linarith
    · right; right; linarith
  have hgap : t ≠ q - p := by
    intro h
    apply hno q (mem_filter.mp hq).1
    have hm := hsym p (mem_filter.mp hp).1
    exact (show -t - p = -q by linarith) ▸ hm
  have hends : r = q + q ∧ t = 2 * (q - p) := by
    rcases htop with h | h | h <;> rcases hbottom with h' | h' | h' <;>
      first | exact ⟨by linarith, by linarith⟩ | exact (hgap (by linarith)).elim
  obtain ⟨a, ha, b, hb, hab⟩ := mem_add.mp (hC (mem_filter.mp hq).1)
  have hqeq : q = p + p := by
    have hap := mem_union.mp (hunion.symm ▸ ha)
    have hbp := mem_union.mp (hunion.symm ▸ hb)
    have hnq (z : ℝ) (hz : z ∈ C) : z ≠ -q := fun h => hno q (mem_filter.mp hq).1 (h ▸ hz)
    rcases hap with hap | han <;> rcases hbp with hbp | hbn
    · rcases hpos a hap with h₁ | h₁ | h₁ <;> rcases hpos b hbp with h₂ | h₂ | h₂ <;> linarith
    · have hb0 := (mem_filter.mp hbn).2
      rcases hpos a hap with h₁ | h₁ | h₁
      · linarith
      · linarith
      · exact (hnq b hb (by linarith [hends.1])).elim
    · have ha0 := (mem_filter.mp han).2
      rcases hpos b hbp with h₁ | h₁ | h₁
      · linarith
      · linarith
      · exact (hnq a ha (by linarith [hends.1])).elim
    · have ha0 := (mem_filter.mp han).2
      have hb0 := (mem_filter.mp hbn).2
      linarith
  apply hno r (mem_filter.mp hr).1
  have hm := hsym q (mem_filter.mp hq).1
  exact (show -t - q = -r by linarith [hends.1, hends.2]) ▸ hm

private theorem isMSTDSet_image_neg {A : Finset ℝ} (hA : IsMSTDSet A) :
    IsMSTDSet (A.image Neg.neg) := by
  classical
  let B := A.image Neg.neg
  have hs : B + B = (A + A).image Neg.neg := by
    ext x
    constructor
    · intro hx
      rcases mem_add.mp hx with ⟨a, ha, b, hb, rfl⟩
      obtain ⟨a', ha', rfl⟩ := mem_image.mp ha
      obtain ⟨b', hb', rfl⟩ := mem_image.mp hb
      exact mem_image.mpr ⟨a' + b', mem_add.mpr ⟨_, ha', _, hb', rfl⟩, neg_add _ _⟩
    · intro hx
      obtain ⟨s, hs, rfl⟩ := mem_image.mp hx
      rcases mem_add.mp hs with ⟨a, ha, b, hb, rfl⟩
      exact mem_add.mpr ⟨-a, mem_image_of_mem _ ha, -b, mem_image_of_mem _ hb, (neg_add _ _).symm⟩
  have hd : B - B = (A - A).image Neg.neg := by
    ext x
    constructor
    · intro hx
      rcases mem_sub.mp hx with ⟨a, ha, b, hb, rfl⟩
      obtain ⟨a', ha', rfl⟩ := mem_image.mp ha
      obtain ⟨b', hb', rfl⟩ := mem_image.mp hb
      exact mem_image.mpr ⟨a' - b', mem_sub.mpr ⟨_, ha', _, hb', rfl⟩, by ring⟩
    · intro hx
      obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
      rcases mem_sub.mp hd with ⟨a, ha, b, hb, rfl⟩
      exact mem_sub.mpr ⟨-a, mem_image_of_mem _ ha, -b, mem_image_of_mem _ hb, by ring⟩
  change (B - B).card < (B + B).card
  rw [hd, hs, card_image_of_injective _ neg_injective, card_image_of_injective _ neg_injective]
  exact hA

private theorem not_isMSTDSet_insert_centered_of_pos {B : Finset ℝ} {x : ℝ}
    (hB₆ : B.card = 6) (hB : ∀ b ∈ B, -b ∈ B) (hx : 0 < x) :
    ¬ IsMSTDSet (insert x B) := by
  classical
  intro hA
  obtain ⟨hadd, hzero⟩ := add_mem_add_of_isMSTDSet_insert hB hA
  let C := B.image fun b => b - x
  have hC₆ : C.card = 6 := by
    change (B.image (fun b => b - x)).card = 6
    rw [card_image_of_injective _ (fun _ _ h => by linarith), hB₆]
  have hsym : ∀ b ∈ C, -(2 * x) - b ∈ C := by
    intro b hb
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨-c, hB _ hc, by ring⟩
  have hC : C ⊆ C + C := by
    intro b hb
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hb
    obtain ⟨u, hu, v, hv, huv⟩ := mem_add.mp (hadd c hc)
    exact mem_add.mpr ⟨u - x, mem_image_of_mem _ hu, v - x, mem_image_of_mem _ hv, by linarith⟩
  have h0 : (0 : ℝ) ∉ C + C := by
    intro h
    obtain ⟨a, ha, b, hb, hab⟩ := mem_add.mp h
    obtain ⟨u, hu, rfl⟩ := mem_image.mp ha
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hb
    exact hzero (mem_add.mpr ⟨u, hu, v, hv, by linarith⟩)
  exact not_subset_add_of_shifted_symmetry hC₆ (by positivity) hsym h0 hC

/-- **Adding a point to a symmetric six-element set does not give more sums than differences.**
Let $B$ be a set of six real numbers such that $b \in B$ implies $-b \in B$. For every real $x$,
$|(B \cup \{x\}) + (B \cup \{x\})| \le |(B \cup \{x\}) - (B \cup \{x\})|$.
The statement includes the case $x \in B$.

The proof follows Do and Nguyen, *An elementary proof that sets of cardinality seven are not
sum-dominant*, arXiv:2609.36415v1, Proposition 3.2 (with the symmetry center fixed at zero). -/
public theorem not_isMSTDSet_insert_negSymmetric_six {B : Finset ℝ} {x : ℝ}
    (hB₆ : B.card = 6) (hB : ∀ b ∈ B, -b ∈ B) : ¬ IsMSTDSet (insert x B) := by
  classical
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · intro hA
    have h := isMSTDSet_image_neg hA
    have hn : B.image Neg.neg = B := by
      ext z
      constructor
      · intro hz
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
        exact hB _ hy
      · intro hz
        exact mem_image.mpr ⟨-z, hB _ hz, neg_neg _⟩
    rw [image_insert, hn] at h
    exact not_isMSTDSet_insert_centered_of_pos hB₆ hB (by linarith) h
  · intro hA
    obtain ⟨b, hb⟩ := card_pos.mp (show 0 < B.card by omega)
    have h := (add_mem_add_of_isMSTDSet_insert hB hA).2
    exact h (mem_add.mpr ⟨b, hb, -b, hB _ hb, by simp⟩)
  · exact not_isMSTDSet_insert_centered_of_pos hB₆ hB hx

/-! ### Representation counts -/

/-- The number of ordered pairs of elements of `A` with sum `s`. -/
private noncomputable def sumRep (A : Finset ℝ) (s : ℝ) : ℕ :=
  ((A ×ˢ A).filter fun p => p.1 + p.2 = s).card

/-- The number of ordered pairs of elements of `A` with difference `d`. -/
private noncomputable def diffRep (A : Finset ℝ) (d : ℝ) : ℕ :=
  ((A ×ˢ A).filter fun p => p.1 - p.2 = d).card

private theorem sumRep_eq_card_filter (A : Finset ℝ) (s : ℝ) :
    sumRep A s = (A.filter fun a => s - a ∈ A).card := by
  unfold sumRep
  apply card_nbij' Prod.fst (fun a => (a, s - a))
  · intro p hp
    simp only [mem_coe, mem_filter, mem_product] at hp ⊢
    have h : s - p.1 = p.2 := by linarith [hp.2]
    exact ⟨hp.1.1, h ▸ hp.1.2⟩
  · intro a ha
    simp only [mem_coe, mem_filter, mem_product] at ha ⊢
    exact ⟨⟨ha.1, ha.2⟩, by ring⟩
  · intro p hp
    simp only [mem_coe, mem_filter, mem_product] at hp
    exact Prod.ext rfl (show s - p.1 = p.2 by linarith [hp.2])
  · intro a _
    rfl

private theorem one_le_sumRep {A : Finset ℝ} {s : ℝ} (hs : s ∈ A + A) : 1 ≤ sumRep A s := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hs
  exact card_pos.mpr ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, rfl⟩⟩

private theorem one_le_diffRep {A : Finset ℝ} {d : ℝ} (hd : d ∈ positiveDifferences A) :
    1 ≤ diffRep A d := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.mp (mem_filter.mp hd).1
  exact card_pos.mpr ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, rfl⟩⟩

private theorem sum_sumRep (A : Finset ℝ) : ∑ s ∈ A + A, sumRep A s = A.card * A.card := by
  rw [← card_product]
  exact (card_eq_sum_card_fiberwise (f := fun p : ℝ × ℝ => p.1 + p.2) fun p hp =>
    add_mem_add (mem_product.mp hp).1 (mem_product.mp hp).2).symm

private theorem sum_diffRep (A : Finset ℝ) : ∑ d ∈ A - A, diffRep A d = A.card * A.card := by
  rw [← card_product]
  exact (card_eq_sum_card_fiberwise (f := fun p : ℝ × ℝ => p.1 - p.2) fun p hp =>
    sub_mem_sub (mem_product.mp hp).1 (mem_product.mp hp).2).symm

private theorem diffRep_zero (A : Finset ℝ) : diffRep A 0 = A.card := by
  unfold diffRep
  apply card_nbij' Prod.fst (fun a => (a, a))
  · intro p hp
    simp only [mem_coe, mem_filter, mem_product] at hp ⊢
    exact hp.1.1
  · intro a ha
    simp only [mem_coe, mem_filter, mem_product] at ha ⊢
    exact ⟨⟨ha, ha⟩, sub_self a⟩
  · intro p hp
    simp only [mem_coe, mem_filter, mem_product] at hp
    exact Prod.ext rfl (show p.1 = p.2 by linarith [hp.2])
  · intro a _
    rfl

private theorem diffRep_neg (A : Finset ℝ) (d : ℝ) : diffRep A (-d) = diffRep A d := by
  unfold diffRep
  apply card_nbij' Prod.swap Prod.swap
  · intro p hp
    simp only [mem_coe, mem_filter, mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, by linarith [hp.2]⟩
  · intro p hp
    simp only [mem_coe, mem_filter, mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, by linarith [hp.2]⟩
  · intro p _
    exact Prod.swap_swap p
  · intro p _
    exact Prod.swap_swap p

/-- The additive energy of `A` counted through differences. -/
private theorem addEnergy_eq_sum_sq_diffRep (A : Finset ℝ) :
    A.addEnergy A = ∑ d ∈ A - A, diffRep A d ^ 2 := by
  have h : A.addEnergy A = A.addEnergy (-A) := by
    unfold addEnergy
    apply card_nbij' (fun x => (x.1, -x.2.2, -x.2.1)) (fun x => (x.1, -x.2.2, -x.2.1))
    · intro x hx
      simp only [mem_coe, mem_filter, mem_product, mem_neg', neg_neg] at hx ⊢
      exact ⟨⟨hx.1.1, hx.1.2.2, hx.1.2.1⟩, by linarith [hx.2]⟩
    · intro x hx
      simp only [mem_coe, mem_filter, mem_product, mem_neg'] at hx ⊢
      exact ⟨⟨hx.1.1, hx.1.2.2, hx.1.2.1⟩, by linarith [hx.2]⟩
    · intro x _
      simp
    · intro x _
      simp
  rw [h, addEnergy_eq_sum_sq', ← sub_eq_add_neg]
  refine sum_congr rfl fun d _ => ?_
  congr 1
  apply card_nbij' (fun p => (p.1, -p.2)) (fun p => (p.1, -p.2))
  · intro p hp
    simp only [mem_coe, mem_filter, mem_product, mem_neg'] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2⟩, by linarith [hp.2]⟩
  · intro p hp
    simp only [mem_coe, mem_filter, mem_product, mem_neg', neg_neg] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2⟩, by linarith [hp.2]⟩
  · intro p _
    simp
  · intro p _
    simp

private theorem sumRep_split (A : Finset ℝ) (s : ℝ) :
    sumRep A s = 2 * ((A ×ˢ A).filter fun p => p.1 + p.2 = s ∧ p.1 < p.2).card +
      (A.filter fun a => a + a = s).card := by
  unfold sumRep
  set F := (A ×ˢ A).filter fun p => p.1 + p.2 = s with hF
  have h₁ := card_filter_add_card_filter_not (s := F) (fun p : ℝ × ℝ => p.1 < p.2)
  have h₂ := card_filter_add_card_filter_not (s := F.filter fun p => ¬ p.1 < p.2)
    (fun p : ℝ × ℝ => p.2 < p.1)
  have h₃ : ((F.filter fun p => ¬ p.1 < p.2).filter fun p => p.2 < p.1).card =
      (F.filter fun p => p.1 < p.2).card := by
    apply card_nbij' Prod.swap Prod.swap
    · intro p hp
      simp only [hF, mem_coe, mem_filter, mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨⟨⟨hp.1.1.1.2, hp.1.1.1.1⟩, by linarith [hp.1.1.2]⟩, hp.2⟩
    · intro p hp
      simp only [hF, mem_coe, mem_filter, mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, by linarith [hp.1.2]⟩, not_lt.mpr hp.2.le⟩, hp.2⟩
    · intro p _
      exact Prod.swap_swap p
    · intro p _
      exact Prod.swap_swap p
  have h₄ : ((F.filter fun p => ¬ p.1 < p.2).filter fun p => ¬ p.2 < p.1).card =
      (A.filter fun a => a + a = s).card := by
    apply card_nbij' Prod.fst (fun a => (a, a))
    · intro p hp
      simp only [hF, mem_coe, mem_filter, mem_product, not_lt] at hp ⊢
      have h : p.1 = p.2 := le_antisymm hp.2 hp.1.2
      exact ⟨hp.1.1.1.1, by rw [← hp.1.1.2, ← h]⟩
    · intro a ha
      simp only [hF, mem_coe, mem_filter, mem_product, lt_irrefl, not_false_eq_true,
        and_true] at ha ⊢
      exact ⟨⟨ha.1, ha.1⟩, ha.2⟩
    · intro p hp
      simp only [hF, mem_coe, mem_filter, mem_product, not_lt] at hp
      exact Prod.ext rfl (le_antisymm hp.2 hp.1.2)
    · intro a _
      rfl
  have h₅ : ((A ×ˢ A).filter fun p => p.1 + p.2 = s ∧ p.1 < p.2) =
      F.filter fun p => p.1 < p.2 := by
    rw [hF, filter_filter]
  beta_reduce at h₁ h₂
  rw [h₅]
  omega

private theorem card_double_le_one (A : Finset ℝ) (s : ℝ) :
    (A.filter fun a => a + a = s).card ≤ 1 :=
  card_le_one.mpr fun a ha b hb => by
    have h₁ := (mem_filter.mp ha).2
    have h₂ := (mem_filter.mp hb).2
    linarith

private theorem rep_identity {r p e : ℕ} (hr : r = 2 * p + e) (he : e ≤ 1) (h₁ : 1 ≤ r)
    (h₅ : r ≤ 5) : r ^ 2 + 8 + 4 * (if r = 3 then 1 else 0) = 6 * r + 3 * e := by
  have hp : p ≤ 2 := by omega
  subst hr
  interval_cases p <;> interval_cases e <;> simp_all

private theorem sum_sub_self_diffRep (A : Finset ℝ) (hA : A.Nonempty) (g : ℕ → ℕ) :
    ∑ d ∈ A - A, g (diffRep A d) =
      g A.card + 2 * ∑ d ∈ positiveDifferences A, g (diffRep A d) := by
  rw [sub_self_eq_insert A hA, sum_insert (zero_notMem_positiveDifferences_union A),
    sum_union (disjoint_positiveDifferences_image_neg A), sum_image neg_injective.injOn,
    diffRep_zero]
  simp only [diffRep_neg]
  ring

private theorem sum_diffRep_positiveDifferences {A : Finset ℝ} (hA : A.card = 7) :
    ∑ d ∈ positiveDifferences A, diffRep A d = 21 := by
  have h := sum_sub_self_diffRep A (card_pos.mp (by omega)) fun n => n
  rw [sum_diffRep, hA] at h
  omega

/-- The counting identity of Do and Nguyen, Lemma 2.1, in the case where no sum has more than
five ordered representations, combined with sum-dominance. -/
private theorem sum_sq_diffRep_le {A : Finset ℝ} (hA : A.card = 7) (hM : IsMSTDSet A)
    (hr : ∀ s, sumRep A s ≤ 5) :
    ∑ d ∈ positiveDifferences A, diffRep A d ^ 2 + 8 * (positiveDifferences A).card +
      2 * ((A + A).filter fun s => sumRep A s = 3).card ≤ 125 := by
  have hne : A.Nonempty := card_pos.mp (by omega)
  have hid : ∑ s ∈ A + A, (sumRep A s ^ 2 + 8 + 4 * (if sumRep A s = 3 then 1 else 0)) =
      ∑ s ∈ A + A, (6 * sumRep A s + 3 * (A.filter fun a => a + a = s).card) :=
    sum_congr rfl fun s hs =>
      rep_identity (sumRep_split A s) (card_double_le_one A s) (one_le_sumRep hs) (hr s)
  have hdouble : ∑ s ∈ A + A, (A.filter fun a => a + a = s).card = 7 := by
    rw [← hA]
    exact (card_eq_sum_card_fiberwise (f := fun a : ℝ => a + a) fun a ha =>
      add_mem_add ha ha).symm
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    ← card_filter, sum_const, smul_eq_mul, sum_sumRep, hdouble, hA] at hid
  have henergy := (addEnergy_eq_sum_sq' A A).symm.trans (addEnergy_eq_sum_sq_diffRep A)
  have hsplit := sum_sub_self_diffRep A hne fun n => n ^ 2
  rw [hsplit, hA] at henergy
  change ∑ s ∈ A + A, sumRep A s ^ 2 = _ at henergy
  have hcard := card_sub_eq A hne
  change (A - A).card < (A + A).card at hM
  omega

private theorem five_mul_le (m : ℕ) : 5 * m + (if m = 1 then 2 else 0) ≤ m ^ 2 + 6 := by
  rcases Nat.lt_or_ge m 4 with h | h
  · interval_cases m <;> simp
  · simp only [show m ≠ 1 by omega, ↓reduceIte]
    nlinarith

private theorem seven_mul_le (m : ℕ) :
    7 * m + (if m = 1 then 6 else if m = 2 then 2 else 0) ≤ m ^ 2 + 12 := by
  rcases Nat.lt_or_ge m 5 with h | h
  · interval_cases m <;> simp
  · simp only [show m ≠ 1 by omega, show m ≠ 2 by omega, ↓reduceIte]
    nlinarith

private theorem add_add_le_sum {D : Finset ℝ} (f : ℝ → ℕ) {x y z : ℝ} (hx : x ∈ D)
    (hy : y ∈ D) (hz : z ∈ D) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    f x + f y + f z ≤ ∑ d ∈ D, f d := by
  have hsub : ({x, y, z} : Finset ℝ) ⊆ D := by
    intro d hd
    simp only [mem_insert, mem_singleton] at hd
    rcases hd with rfl | rfl | rfl <;> assumption
  calc f x + f y + f z = ∑ d ∈ ({x, y, z} : Finset ℝ), f d := by
        rw [sum_insert (by simp [hxy, hxz]), sum_insert (by simp [hyz]), sum_singleton,
          add_assoc]
    _ ≤ _ := sum_le_sum_of_subset hsub

/-- Two positive differences with unique representations contradict sum-dominance
(Do–Nguyen, Proposition 4.1, inequality (4.3)). -/
private theorem false_of_two_unique {A : Finset ℝ} (hA : A.card = 7) (hM : IsMSTDSet A)
    (hr : ∀ s, sumRep A s ≤ 5) {d₁ d₂ : ℝ} (h₁ : d₁ ∈ positiveDifferences A)
    (h₂ : d₂ ∈ positiveDifferences A) (hne : d₁ ≠ d₂) (hm₁ : diffRep A d₁ ≤ 1)
    (hm₂ : diffRep A d₂ ≤ 1) : False := by
  have hc := sum_sq_diffRep_le hA hM hr
  have hs := sum_diffRep_positiveDifferences hA
  have e₁ : diffRep A d₁ = 1 := le_antisymm hm₁ (one_le_diffRep h₁)
  have e₂ : diffRep A d₂ = 1 := le_antisymm hm₂ (one_le_diffRep h₂)
  have w₁ := sum_le_sum fun d (_ : d ∈ positiveDifferences A) => five_mul_le (diffRep A d)
  have w₂ := sum_le_sum fun d (_ : d ∈ positiveDifferences A) => seven_mul_le (diffRep A d)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hs] at w₁ w₂
  have p₁ := add_le_sum (f := fun d => if diffRep A d = 1 then 2 else 0)
    (fun _ _ => Nat.zero_le _) h₁ h₂ hne
  have p₂ := add_le_sum
    (f := fun d => if diffRep A d = 1 then 6 else if diffRep A d = 2 then 2 else 0)
    (fun _ _ => Nat.zero_le _) h₁ h₂ hne
  simp only [e₁, e₂, ↓reduceIte] at p₁ p₂
  omega

/-- The three largest positive differences with multiplicities `1, 2, 2`, together with a sum
represented exactly three times, contradict sum-dominance (Do–Nguyen, inequality (4.9)). -/
private theorem false_of_three_largest {A : Finset ℝ} (hA : A.card = 7) (hM : IsMSTDSet A)
    (hr : ∀ s, sumRep A s ≤ 5) {d₁ d₂ d₃ : ℝ} (h₁ : d₁ ∈ positiveDifferences A)
    (h₂ : d₂ ∈ positiveDifferences A) (h₃ : d₃ ∈ positiveDifferences A) (h₁₂ : d₁ ≠ d₂)
    (h₁₃ : d₁ ≠ d₃) (h₂₃ : d₂ ≠ d₃) (hm₁ : diffRep A d₁ ≤ 1) (hm₂ : diffRep A d₂ ≤ 2)
    (hm₃ : diffRep A d₃ ≤ 2) {s : ℝ} (hs : s ∈ A + A) (hs₃ : sumRep A s = 3) : False := by
  have hc := sum_sq_diffRep_le hA hM hr
  have hsum := sum_diffRep_positiveDifferences hA
  have hh : 1 ≤ ((A + A).filter fun s => sumRep A s = 3).card :=
    card_pos.mpr ⟨s, mem_filter.mpr ⟨hs, hs₃⟩⟩
  have e₁ : diffRep A d₁ = 1 := le_antisymm hm₁ (one_le_diffRep h₁)
  have g₂ := one_le_diffRep h₂
  have g₃ := one_le_diffRep h₃
  have w₁ := sum_le_sum fun d (_ : d ∈ positiveDifferences A) => five_mul_le (diffRep A d)
  have w₂ := sum_le_sum fun d (_ : d ∈ positiveDifferences A) => seven_mul_le (diffRep A d)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hsum] at w₁ w₂
  have p₁ := single_le_sum (f := fun d => if diffRep A d = 1 then 2 else 0)
    (fun _ _ => Nat.zero_le _) h₁
  have p₂ := add_add_le_sum
    (fun d => if diffRep A d = 1 then 6 else if diffRep A d = 2 then 2 else 0) h₁ h₂ h₃ h₁₂ h₁₃
    h₂₃
  have q₂ : 2 ≤ if diffRep A d₂ = 1 then 6 else if diffRep A d₂ = 2 then 2 else 0 := by
    rcases (show diffRep A d₂ = 1 ∨ diffRep A d₂ = 2 by omega) with h | h <;> simp [h]
  have q₃ : 2 ≤ if diffRep A d₃ = 1 then 6 else if diffRep A d₃ = 2 then 2 else 0 := by
    rcases (show diffRep A d₃ = 1 ∨ diffRep A d₃ = 2 by omega) with h | h <;> simp [h]
  simp only [e₁, ↓reduceIte] at p₁ p₂
  omega

private theorem diffRep_le_one {A : Finset ℝ} {d : ℝ} (p : ℝ × ℝ)
    (h : ∀ x ∈ A, ∀ y ∈ A, x - y = d → (x, y) = p) : diffRep A d ≤ 1 := by
  refine card_le_one.mpr fun q hq q' hq' => ?_
  simp only [mem_filter, mem_product] at hq hq'
  exact (h _ hq.1.1 _ hq.1.2 hq.2).trans (h _ hq'.1.1 _ hq'.1.2 hq'.2).symm

private theorem diffRep_le_two {A : Finset ℝ} {d : ℝ} (p p' : ℝ × ℝ)
    (h : ∀ x ∈ A, ∀ y ∈ A, x - y = d → (x, y) = p ∨ (x, y) = p') : diffRep A d ≤ 2 := by
  refine (card_le_card fun q hq => ?_).trans (card_le_two (a := p) (b := p'))
  simp only [mem_filter, mem_product] at hq
  rcases h _ hq.1.1 _ hq.1.2 hq.2 with h' | h' <;> simp [← h']

private theorem sumRep_eq_three {A : Finset ℝ} {s x y z : ℝ} (hxy : x < y) (hyz : y < z)
    (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) (hsx : s - x ∈ A) (hsy : s - y ∈ A)
    (hsz : s - z ∈ A) (h : ∀ w ∈ A, s - w ∈ A → w = x ∨ w = y ∨ w = z) : sumRep A s = 3 := by
  rw [sumRep_eq_card_filter]
  have heq : (A.filter fun a => s - a ∈ A) = {x, y, z} := by
    ext w
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · exact fun hw => h w hw.1 hw.2
    · rintro (rfl | rfl | rfl)
      exacts [⟨hx, hsx⟩, ⟨hy, hsy⟩, ⟨hz, hsz⟩]
  rw [heq]
  exact card_eq_three.mpr ⟨x, y, z, hxy.ne, (hxy.trans hyz).ne, hyz.ne, rfl⟩

private theorem six_le_sumRep {A : Finset ℝ} {s x : ℝ} (hA : A.card = 7) (hx : x ∈ A)
    (h : ∀ w ∈ A, w ≠ x → s - w ∈ A) : 6 ≤ sumRep A s := by
  rw [sumRep_eq_card_filter]
  have hsub : A.erase x ⊆ A.filter fun a => s - a ∈ A := fun w hw =>
    mem_filter.mpr ⟨mem_of_mem_erase hw, h w (mem_of_mem_erase hw) (ne_of_mem_erase hw)⟩
  have := card_le_card hsub
  rw [card_erase_of_mem hx, hA] at this
  omega

/-- Splits a statement about a pair of elements of a seven-point set into its 49 cases. -/
local macro "pair_cases " hmem:ident : tactic => `(tactic| (
  intro x hx y hy hxy
  rw [$hmem:ident] at hx hy
  rcases hx with h | h | h | h | h | h | h <;> subst h <;>
    rcases hy with h | h | h | h | h | h | h <;> subst h <;>
    first | (simp; done) | (exfalso; linarith)))

/-- Splits a statement about an element `w` of a seven-point set, with `s - w` in the set, into
its 49 cases. -/
local macro "fibre_cases " hmem:ident : tactic => `(tactic| (
  intro w hw hsw
  rw [$hmem:ident] at hw hsw
  rcases hw with h | h | h | h | h | h | h <;> subst h <;>
    rcases hsw with h | h | h | h | h | h | h <;>
    first | (simp; done) | (exfalso; linarith)))

section Sorted

/-! The lemmas of this section concern a set `A` with seven elements `a₀ < ⋯ < a₆`. -/

variable {A : Finset ℝ} {a₀ a₁ a₂ a₃ a₄ a₅ a₆ : ℝ}

/-- The largest positive difference has one representation. -/
private theorem diffRep_top
    (hs : a₀ < a₁ ∧ a₁ < a₂ ∧ a₂ < a₃ ∧ a₃ < a₄ ∧ a₄ < a₅ ∧ a₅ < a₆)
    (hmem : ∀ x, x ∈ A ↔ x = a₀ ∨ x = a₁ ∨ x = a₂ ∨ x = a₃ ∨ x = a₄ ∨ x = a₅ ∨ x = a₆) :
    diffRep A (a₆ - a₀) ≤ 1 := by
  obtain ⟨_, _, _, _, _, _⟩ := hs
  exact diffRep_le_one (a₆, a₀) (by pair_cases hmem)

/-- The second largest positive difference is the larger of `a₆ - a₁` and `a₅ - a₀`; when they
differ, it has one representation. -/
private theorem diffRep_second_left
    (hs : a₀ < a₁ ∧ a₁ < a₂ ∧ a₂ < a₃ ∧ a₃ < a₄ ∧ a₄ < a₅ ∧ a₅ < a₆)
    (hmem : ∀ x, x ∈ A ↔ x = a₀ ∨ x = a₁ ∨ x = a₂ ∨ x = a₃ ∨ x = a₄ ∨ x = a₅ ∨ x = a₆)
    (h : a₅ - a₀ < a₆ - a₁) : diffRep A (a₆ - a₁) ≤ 1 := by
  obtain ⟨_, _, _, _, _, _⟩ := hs
  exact diffRep_le_one (a₆, a₁) (by pair_cases hmem)

private theorem diffRep_second_right
    (hs : a₀ < a₁ ∧ a₁ < a₂ ∧ a₂ < a₃ ∧ a₃ < a₄ ∧ a₄ < a₅ ∧ a₅ < a₆)
    (hmem : ∀ x, x ∈ A ↔ x = a₀ ∨ x = a₁ ∨ x = a₂ ∨ x = a₃ ∨ x = a₄ ∨ x = a₅ ∨ x = a₆)
    (h : a₆ - a₁ < a₅ - a₀) : diffRep A (a₅ - a₀) ≤ 1 := by
  obtain ⟨_, _, _, _, _, _⟩ := hs
  exact diffRep_le_one (a₅, a₀) (by pair_cases hmem)

private theorem diffRep_second_eq
    (hs : a₀ < a₁ ∧ a₁ < a₂ ∧ a₂ < a₃ ∧ a₃ < a₄ ∧ a₄ < a₅ ∧ a₅ < a₆)
    (hmem : ∀ x, x ∈ A ↔ x = a₀ ∨ x = a₁ ∨ x = a₂ ∨ x = a₃ ∨ x = a₄ ∨ x = a₅ ∨ x = a₆)
    (h : a₅ - a₀ = a₆ - a₁) : diffRep A (a₅ - a₀) ≤ 2 := by
  obtain ⟨_, _, _, _, _, _⟩ := hs
  exact diffRep_le_two (a₆, a₁) (a₅, a₀) (by pair_cases hmem)

/-- When `a₅ - a₀ = a₆ - a₁`, the third largest positive difference is the largest of
`a₆ - a₂`, `a₅ - a₁` and `a₄ - a₀`; it has one representation when only one of them attains it.
The two lemmas after these treat a tie. -/
private theorem diffRep_third_left
    (hs : a₀ < a₁ ∧ a₁ < a₂ ∧ a₂ < a₃ ∧ a₃ < a₄ ∧ a₄ < a₅ ∧ a₅ < a₆)
    (hmem : ∀ x, x ∈ A ↔ x = a₀ ∨ x = a₁ ∨ x = a₂ ∨ x = a₃ ∨ x = a₄ ∨ x = a₅ ∨ x = a₆)
    (h : a₅ - a₀ = a₆ - a₁) (h₂ : a₅ - a₁ < a₆ - a₂) (h₃ : a₄ - a₀ < a₆ - a₂) :
    diffRep A (a₆ - a₂) ≤ 1 := by
  obtain ⟨_, _, _, _, _, _⟩ := hs
  exact diffRep_le_one (a₆, a₂) (by pair_cases hmem)

private theorem diffRep_third_middle
    (hs : a₀ < a₁ ∧ a₁ < a₂ ∧ a₂ < a₃ ∧ a₃ < a₄ ∧ a₄ < a₅ ∧ a₅ < a₆)
    (hmem : ∀ x, x ∈ A ↔ x = a₀ ∨ x = a₁ ∨ x = a₂ ∨ x = a₃ ∨ x = a₄ ∨ x = a₅ ∨ x = a₆)
    (h : a₅ - a₀ = a₆ - a₁) (h₁ : a₆ - a₂ < a₅ - a₁) (h₃ : a₄ - a₀ < a₅ - a₁) :
    diffRep A (a₅ - a₁) ≤ 1 := by
  obtain ⟨_, _, _, _, _, _⟩ := hs
  exact diffRep_le_one (a₅, a₁) (by pair_cases hmem)

private theorem diffRep_third_right
    (hs : a₀ < a₁ ∧ a₁ < a₂ ∧ a₂ < a₃ ∧ a₃ < a₄ ∧ a₄ < a₅ ∧ a₅ < a₆)
    (hmem : ∀ x, x ∈ A ↔ x = a₀ ∨ x = a₁ ∨ x = a₂ ∨ x = a₃ ∨ x = a₄ ∨ x = a₅ ∨ x = a₆)
    (h : a₅ - a₀ = a₆ - a₁) (h₁ : a₆ - a₂ < a₄ - a₀) (h₂ : a₅ - a₁ < a₄ - a₀) :
    diffRep A (a₄ - a₀) ≤ 1 := by
  obtain ⟨_, _, _, _, _, _⟩ := hs
  exact diffRep_le_one (a₄, a₀) (by pair_cases hmem)

private theorem diffRep_third_eq_left
    (hs : a₀ < a₁ ∧ a₁ < a₂ ∧ a₂ < a₃ ∧ a₃ < a₄ ∧ a₄ < a₅ ∧ a₅ < a₆)
    (hmem : ∀ x, x ∈ A ↔ x = a₀ ∨ x = a₁ ∨ x = a₂ ∨ x = a₃ ∨ x = a₄ ∨ x = a₅ ∨ x = a₆)
    (h : a₅ - a₀ = a₆ - a₁) (h₂ : a₅ - a₁ = a₆ - a₂) (h₃ : a₄ - a₀ < a₆ - a₂) :
    diffRep A (a₆ - a₂) ≤ 2 := by
  obtain ⟨_, _, _, _, _, _⟩ := hs
  exact diffRep_le_two (a₆, a₂) (a₅, a₁) (by pair_cases hmem)

private theorem diffRep_third_eq_right
    (hs : a₀ < a₁ ∧ a₁ < a₂ ∧ a₂ < a₃ ∧ a₃ < a₄ ∧ a₄ < a₅ ∧ a₅ < a₆)
    (hmem : ∀ x, x ∈ A ↔ x = a₀ ∨ x = a₁ ∨ x = a₂ ∨ x = a₃ ∨ x = a₄ ∨ x = a₅ ∨ x = a₆)
    (h : a₅ - a₀ = a₆ - a₁) (h₂ : a₅ - a₁ = a₄ - a₀) (h₁ : a₆ - a₂ < a₄ - a₀) :
    diffRep A (a₄ - a₀) ≤ 2 := by
  obtain ⟨_, _, _, _, _, _⟩ := hs
  exact diffRep_le_two (a₅, a₁) (a₄, a₀) (by pair_cases hmem)

/-- If `a₀, a₁, a₂` are in arithmetic progression, `2 a₁` has three ordered representations. -/
private theorem sumRep_bottom
    (hs : a₀ < a₁ ∧ a₁ < a₂ ∧ a₂ < a₃ ∧ a₃ < a₄ ∧ a₄ < a₅ ∧ a₅ < a₆)
    (hmem : ∀ x, x ∈ A ↔ x = a₀ ∨ x = a₁ ∨ x = a₂ ∨ x = a₃ ∨ x = a₄ ∨ x = a₅ ∨ x = a₆)
    (h : a₁ - a₀ = a₂ - a₁) : sumRep A (a₁ + a₁) = 3 := by
  obtain ⟨h₀₁, h₁₂, _, _, _, _⟩ := hs
  have mem (x : ℝ) (hx : x = a₀ ∨ x = a₁ ∨ x = a₂) : x ∈ A := (hmem x).mpr (by tauto)
  exact sumRep_eq_three h₀₁ h₁₂ (mem _ (by simp)) (mem _ (by simp)) (mem _ (by simp))
    (mem _ (Or.inr (Or.inr (by linarith)))) (mem _ (Or.inr (Or.inl (by ring))))
    (mem _ (Or.inl (by linarith))) (by fibre_cases hmem)

/-- If `a₄, a₅, a₆` are in arithmetic progression, `2 a₅` has three ordered representations. -/
private theorem sumRep_top
    (hs : a₀ < a₁ ∧ a₁ < a₂ ∧ a₂ < a₃ ∧ a₃ < a₄ ∧ a₄ < a₅ ∧ a₅ < a₆)
    (hmem : ∀ x, x ∈ A ↔ x = a₀ ∨ x = a₁ ∨ x = a₂ ∨ x = a₃ ∨ x = a₄ ∨ x = a₅ ∨ x = a₆)
    (h : a₅ - a₄ = a₆ - a₅) : sumRep A (a₅ + a₅) = 3 := by
  obtain ⟨_, _, _, _, h₄₅, h₅₆⟩ := hs
  have mem (x : ℝ) (hx : x = a₄ ∨ x = a₅ ∨ x = a₆) : x ∈ A := (hmem x).mpr (by tauto)
  exact sumRep_eq_three h₄₅ h₅₆ (mem _ (by simp)) (mem _ (by simp)) (mem _ (by simp))
    (mem _ (Or.inr (Or.inr (by linarith)))) (mem _ (Or.inr (Or.inl (by ring))))
    (mem _ (Or.inl (by linarith))) (by fibre_cases hmem)

/-- **Do–Nguyen, Proposition 4.1**, for a seven-element set listed in increasing order, in which
no sum has more than five ordered representations. -/
private theorem not_isMSTDSet_of_sorted
    (hs : a₀ < a₁ ∧ a₁ < a₂ ∧ a₂ < a₃ ∧ a₃ < a₄ ∧ a₄ < a₅ ∧ a₅ < a₆)
    (hmem : ∀ x, x ∈ A ↔ x = a₀ ∨ x = a₁ ∨ x = a₂ ∨ x = a₃ ∨ x = a₄ ∨ x = a₅ ∨ x = a₆)
    (hA : A.card = 7) (hr : ∀ s, sumRep A s ≤ 5) : ¬ IsMSTDSet A := by
  intro hM
  obtain ⟨h₀₁, h₁₂, h₂₃, h₃₄, h₄₅, h₅₆⟩ := hs
  have mem (x : ℝ) (hx : x = a₀ ∨ x = a₁ ∨ x = a₂ ∨ x = a₃ ∨ x = a₄ ∨ x = a₅ ∨ x = a₆) :
      x ∈ A := (hmem x).mpr hx
  have hD {x y : ℝ} (hx : x ∈ A) (hy : y ∈ A) (hxy : y < x) : x - y ∈ positiveDifferences A :=
    mem_filter.mpr ⟨sub_mem_sub hx hy, sub_pos.mpr hxy⟩
  have ha₀ := mem a₀ (by simp)
  have ha₁ := mem a₁ (by simp)
  have ha₂ := mem a₂ (by simp)
  have ha₄ := mem a₄ (by simp)
  have ha₅ := mem a₅ (by simp)
  have ha₆ := mem a₆ (by simp)
  have hs := And.intro h₀₁ (And.intro h₁₂ (And.intro h₂₃ (And.intro h₃₄ (And.intro h₄₅ h₅₆))))
  have hL := diffRep_top hs hmem
  have hLD := hD ha₆ ha₀ (by linarith)
  -- The second largest difference is `max (a₆ - a₁) (a₅ - a₀)`, and is represented twice.
  rcases lt_trichotomy (a₅ - a₀) (a₆ - a₁) with h₂ | h₂ | h₂
  · exact false_of_two_unique hA hM hr hLD (hD ha₆ ha₁ (by linarith)) (by intro h; linarith) hL
      (diffRep_second_left hs hmem h₂)
  rotate_left
  · exact false_of_two_unique hA hM hr hLD (hD ha₅ ha₀ (by linarith)) (by intro h; linarith) hL
      (diffRep_second_right hs hmem h₂)
  have hm₂ := diffRep_second_eq hs hmem h₂
  have hD₂ := hD ha₅ ha₀ (by linarith)
  -- If `a₆ - a₂ = a₄ - a₀`, the sum `a₀ + a₆` has six ordered representations.
  by_cases h₁₃ : a₆ - a₂ = a₄ - a₀
  · refine absurd (hr (a₀ + a₆)) (not_le.mpr (Nat.lt_of_lt_of_le (by norm_num)
      (six_le_sumRep hA (mem a₃ (by simp)) fun w hw hne => ?_)))
    rw [hmem] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact mem _ (by right; right; right; right; right; right; ring)
    · exact mem _ (by right; right; right; right; right; left; linarith)
    · exact mem _ (by right; right; right; right; left; linarith)
    · exact absurd rfl hne
    · exact mem _ (by right; right; left; linarith)
    · exact mem _ (by right; left; linarith)
    · exact mem _ (by left; ring)
  -- Otherwise the third largest difference is `a₆ - a₂`, `a₅ - a₁` or `a₄ - a₀`.
  rcases lt_or_gt_of_ne h₁₃ with h₁₃ | h₁₃
  · rcases lt_trichotomy (a₅ - a₁) (a₄ - a₀) with h₂₃ | h₂₃ | h₂₃
    · exact false_of_two_unique hA hM hr hLD (hD ha₄ ha₀ (by linarith)) (by intro h; linarith)
        hL (diffRep_third_right hs hmem h₂ h₁₃ h₂₃)
    · exact false_of_three_largest hA hM hr hLD hD₂ (hD ha₄ ha₀ (by linarith))
        (by intro h; linarith) (by intro h; linarith) (by intro h; linarith) hL hm₂
        (diffRep_third_eq_right hs hmem h₂ h₂₃ h₁₃) (add_mem_add ha₅ ha₅)
        (sumRep_top hs hmem (by linarith))
    · exact false_of_two_unique hA hM hr hLD (hD ha₅ ha₁ (by linarith)) (by intro h; linarith)
        hL (diffRep_third_middle hs hmem h₂ (by linarith) h₂₃)
  · rcases lt_trichotomy (a₅ - a₁) (a₆ - a₂) with h₂₁ | h₂₁ | h₂₁
    · exact false_of_two_unique hA hM hr hLD (hD ha₆ ha₂ (by linarith)) (by intro h; linarith)
        hL (diffRep_third_left hs hmem h₂ h₂₁ h₁₃)
    · exact false_of_three_largest hA hM hr hLD hD₂ (hD ha₆ ha₂ (by linarith))
        (by intro h; linarith) (by intro h; linarith) (by intro h; linarith) hL hm₂
        (diffRep_third_eq_left hs hmem h₂ h₂₁ h₁₃) (add_mem_add ha₁ ha₁)
        (sumRep_bottom hs hmem (by linarith))
    · exact false_of_two_unique hA hM hr hLD (hD ha₅ ha₁ (by linarith)) (by intro h; linarith)
        hL (diffRep_third_middle hs hmem h₂ h₂₁ (by linarith))

end Sorted

private theorem isMSTDSet_image_add {A : Finset ℝ} (t : ℝ) (hA : IsMSTDSet A) :
    IsMSTDSet (A.image (· + t)) := by
  have hs : A.image (· + t) + A.image (· + t) = (A + A).image (· + (t + t)) := by
    ext x
    simp only [mem_add, mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, by ring⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨a + t, ⟨a, ha, rfl⟩, b + t, ⟨b, hb, rfl⟩, by ring⟩
  have hd : A.image (· + t) - A.image (· + t) = A - A := by
    ext x
    simp only [mem_sub, mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a, ha, b, hb, by ring⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨a + t, ⟨a, ha, rfl⟩, b + t, ⟨b, hb, rfl⟩, by ring⟩
  change (A.image (· + t) - A.image (· + t)).card < (A.image (· + t) + A.image (· + t)).card
  rw [hs, hd, card_image_of_injective _ (add_left_injective _)]
  exact hA

/-- If some sum has at least six ordered representations, the set contains a symmetric subset of
six elements, or is itself symmetric, and is not sum-dominant. -/
private theorem not_isMSTDSet_of_six_le_sumRep {A : Finset ℝ} (hA : A.card = 7) {s : ℝ}
    (hs : 6 ≤ sumRep A s) : ¬ IsMSTDSet A := by
  rw [sumRep_eq_card_filter] at hs
  set F := A.filter fun a => s - a ∈ A with hF
  have hFA : F ⊆ A := filter_subset _ _
  have hFsym (a : ℝ) (ha : a ∈ F) : s - a ∈ F := by
    rw [hF, mem_filter] at ha ⊢
    exact ⟨ha.2, by simpa using ha.1⟩
  have hFle : F.card ≤ 7 := hA ▸ card_le_card hFA
  intro hM
  rcases (show F.card = 6 ∨ F.card = 7 by omega) with h6 | h7
  · obtain ⟨x, hxA, hxF⟩ : ∃ x ∈ A, x ∉ F := by
      by_contra! h
      have := card_le_card fun x (hx : x ∈ A) => h x hx
      omega
    have hAeq : insert x F = A :=
      eq_of_subset_of_card_le (insert_subset hxA hFA) (by rw [card_insert_of_notMem hxF]; omega)
    have hM' := isMSTDSet_image_add (-(s / 2)) hM
    rw [← hAeq, image_insert] at hM'
    refine not_isMSTDSet_insert_negSymmetric_six (B := F.image (· + -(s / 2))) ?_ ?_ hM'
    · rw [card_image_of_injective _ (add_left_injective _), h6]
    · intro b hb
      obtain ⟨c, hc, rfl⟩ := mem_image.mp hb
      exact mem_image.mpr ⟨s - c, hFsym c hc, by ring⟩
  · have hFA' : F = A := eq_of_subset_of_card_le hFA (by omega)
    have hsub : A + A ⊆ (A - A).image (· + s) := by
      intro z hz
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hz
      rw [← hFA'] at hb
      exact mem_image.mpr ⟨a - (s - b), sub_mem_sub ha (hFsym b hb |> hFA), by ring⟩
    exact absurd hM (not_lt.mpr ((card_le_card hsub).trans card_image_le))

/-- **No seven-element MSTD set of real numbers.** Every set $A$ of seven real numbers satisfies
$|A + A| \le |A - A|$.

Source: Thai Duong Do and Van Thien Nguyen, *An elementary proof that sets of cardinality seven
are not sum-dominant*, arXiv:2609.36415v1, Theorem 1.1. -/
public theorem not_isMSTDSet_of_card_eq_seven {A : Finset ℝ} (hA : A.card = 7) :
    ¬ IsMSTDSet A := by
  by_cases hr : ∀ s, sumRep A s ≤ 5
  · have he (i j : Fin 7) (h : i < j) :
        A.orderEmbOfFin hA i < A.orderEmbOfFin hA j := (A.orderEmbOfFin hA).strictMono h
    refine not_isMSTDSet_of_sorted ⟨he 0 1 (by decide), he 1 2 (by decide),
      he 2 3 (by decide), he 3 4 (by decide), he 4 5 (by decide), he 5 6 (by decide)⟩
      (fun x => ?_) hA hr
    constructor
    · intro hx
      rw [← image_orderEmbOfFin_univ A hA] at hx
      obtain ⟨i, -, rfl⟩ := mem_image.mp hx
      fin_cases i <;> simp
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> exact orderEmbOfFin_mem A hA _
  · push Not at hr
    obtain ⟨s, hs⟩ := hr
    exact not_isMSTDSet_of_six_le_sumRep hA hs

/-- **Hegarty: no seven-element MSTD set of integers.** No set of seven integers, viewed as a set
of real numbers, is an MSTD set.

Source: Anupriya Shetty and B. R. Shankar, *On The Minimum Cardinality of MPTQ Sets*,
INTEGERS 24 (2024), Article A96, Theorem 1 (`integers-2024-A96-thm-1`). -/
public theorem not_isMSTDSet_int_of_card_eq_seven (A : Finset ℤ) (hA : A.card = 7) :
    ¬ IsMSTDSet (A.image ((↑) : ℤ → ℝ)) :=
  not_isMSTDSet_of_card_eq_seven (by rw [card_image_of_injective _ Int.cast_injective, hA])

end MetaMathlibExt
