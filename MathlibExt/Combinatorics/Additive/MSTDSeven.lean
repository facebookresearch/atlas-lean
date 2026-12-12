/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.IrrationalStepProgressions
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Sum and difference counts for seven-element sets

The initial bounds use the strictly ordered pairs and the diagonal for sums, and the
positive differences, their negatives, and zero for differences. See P. V. Hegarty,
*Some explicit constructions of sets with more sums than differences*, Acta Arithmetica
130 (2007), 61–77, Section 2.
-/

namespace MetaMathlibExt

open scoped Pointwise
open Finset

private noncomputable def positiveDifferences (A : Finset ℝ) : Finset ℝ := (A - A).filter (0 < ·)

private theorem card_sub_eq (A : Finset ℝ) (hA : A.Nonempty) :
    (A - A).card = 2 * (positiveDifferences A).card + 1 := by
  classical
  let D := positiveDifferences A
  let negD := D.image Neg.neg
  have hd (x : ℝ) : x ∈ D ↔ x ∈ A - A ∧ 0 < x := mem_filter
  have hn (x : ℝ) : x ∈ negD ↔ -x ∈ D := by
    simp [negD, mem_image, neg_eq_iff_eq_neg]
  have hneg {x : ℝ} (hx : x ∈ A - A) : -x ∈ A - A := by
    rcases mem_sub.mp hx with ⟨a, ha, b, hb, rfl⟩
    exact mem_sub.mpr ⟨b, hb, a, ha, (neg_sub a b).symm⟩
  have hzero : (0 : ℝ) ∈ A - A := by
    obtain ⟨a, ha⟩ := hA
    exact mem_sub.mpr ⟨a, ha, a, ha, sub_self a⟩
  have hdecomp : A - A = insert 0 (D ∪ negD) := by
    ext x
    simp only [mem_insert, mem_union, hn, hd]
    constructor
    · intro hx
      rcases lt_trichotomy x 0 with hlt | rfl | hgt
      · exact Or.inr (Or.inr ⟨hneg hx, neg_pos.mpr hlt⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨hx, hgt⟩)
    · rintro (rfl | ⟨hx, -⟩ | ⟨hx, -⟩)
      · exact hzero
      · exact hx
      · simpa only [neg_neg] using hneg hx
  have hdisj : Disjoint D negD := Finset.disjoint_left.mpr fun x hx hy => by
    have hpos := (hd x).mp hx |>.2
    have hnegpos := (hd (-x)).mp ((hn x).mp hy) |>.2
    linarith
  have h0 : (0 : ℝ) ∉ D ∪ negD := by simp [hd, hn]
  have hnegCard : negD.card = D.card :=
    Finset.card_image_of_injective D (neg_injective : Function.Injective (Neg.neg : ℝ → ℝ))
  rw [hdecomp, Finset.card_insert_of_notMem h0, Finset.card_union_of_disjoint hdisj, hnegCard]
  change D.card + D.card + 1 = 2 * D.card + 1
  omega

private theorem card_add_le (A : Finset ℝ) : (A + A).card ≤ A.card.choose 2 + A.card := by
  classical
  let P := (A ×ˢ A).filter fun p => p.1 < p.2
  let U := P.image fun p => p.1 + p.2
  let V := A.image fun a => a + a
  have hUV : A + A ⊆ U ∪ V := by
    intro x hx
    rcases mem_add.mp hx with ⟨a, ha, b, hb, rfl⟩
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact mem_union_left _ (mem_image.mpr ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩,
        hlt⟩, rfl⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨a, ha, rfl⟩)
    · exact mem_union_left _ (mem_image.mpr ⟨(b, a), mem_filter.mpr ⟨mem_product.mpr ⟨hb, ha⟩,
        hgt⟩, add_comm b a⟩)
  calc
    (A + A).card ≤ (U ∪ V).card := card_le_card hUV
    _ ≤ U.card + V.card := card_union_le _ _
    _ ≤ P.card + A.card := Nat.add_le_add card_image_le card_image_le
    _ = _ := by rw [show P.card = A.card.choose 2 from card_product_filter_lt]

private theorem not_isMSTDSet_of_fourteen_positive_differences {A : Finset ℝ} (hA : A.card = 7)
    (hD : 14 ≤ (positiveDifferences A).card) : ¬ IsMSTDSet A := by
  have h : A.Nonempty := card_pos.mp (by omega)
  have hu := card_add_le A
  have hnum : Nat.choose 7 2 + 7 = 28 := by decide
  rw [hA, hnum] at hu
  have hl := card_sub_eq A h
  change ¬ (A - A).card < (A + A).card
  omega

private noncomputable def increasingPairs (A : Finset ℝ) : Finset (ℝ × ℝ) :=
  (A ×ˢ A).filter fun p => p.1 < p.2

private theorem positiveDifferences_eq_image (A : Finset ℝ) :
    positiveDifferences A = (increasingPairs A).image fun p => p.2 - p.1 := by
  classical
  ext d
  simp only [positiveDifferences, increasingPairs, mem_filter, mem_sub, mem_image, mem_product]
  constructor
  · rintro ⟨⟨a, ha, b, hb, rfl⟩, hd⟩
    exact ⟨(b, a), ⟨⟨hb, ha⟩, sub_pos.mp hd⟩, rfl⟩
  · rintro ⟨⟨b, a⟩, ⟨⟨hb, ha⟩, hba⟩, rfl⟩
    exact ⟨⟨a, ha, b, hb, rfl⟩, sub_pos.mpr hba⟩

private noncomputable def differenceMultiplicity (A : Finset ℝ) (d : ℝ) : ℕ :=
  ((increasingPairs A).filter fun p => p.2 - p.1 = d).card

private theorem sum_differenceMultiplicity (A : Finset ℝ) :
    ∑ d ∈ positiveDifferences A, differenceMultiplicity A d = A.card.choose 2 := by
  classical
  rw [positiveDifferences_eq_image A]
  calc
    _ = (increasingPairs A).card :=
      (card_eq_sum_card_image (fun p : ℝ × ℝ => p.2 - p.1) (increasingPairs A)).symm
    _ = _ := card_product_filter_lt

private theorem positiveDifferences_nonempty_of_card {A : Finset ℝ} (hA : 2 ≤ A.card) :
    (positiveDifferences A).Nonempty := by
  classical
  rw [positiveDifferences_eq_image A, image_nonempty]
  apply card_pos.mp
  change 0 < ((A ×ˢ A).filter fun p => p.1 < p.2).card
  rw [card_product_filter_lt]
  exact Nat.choose_pos hA

private theorem two_mul_le_choose_two_add (n : ℕ) : 2 * n ≤ n.choose 2 + 3 := by
  induction n with
  | zero => decide
  | succ n ih =>
    by_cases hn : 2 ≤ n
    · have h : (n + 1).choose 2 = n.choose 2 + n := by
        simpa [Nat.choose_one_right, add_comm] using (Nat.choose_succ_succ n 1)
      omega
    · interval_cases n <;> decide

private theorem three_mul_le_choose_two_add (n : ℕ) : 3 * n ≤ n.choose 2 + 6 := by
  induction n with
  | zero => decide
  | succ n ih =>
    by_cases hn : 3 ≤ n
    · have h : (n + 1).choose 2 = n.choose 2 + n := by
        simpa [Nat.choose_one_right, add_comm] using (Nat.choose_succ_succ n 1)
      omega
    · interval_cases n <;> decide

/-- Two affine lower bounds for the number of collisions between representations.
These are the integer lower bounds touching the binomial coefficient at 2, 3 and 3, 4. -/
private theorem collision_lower_bounds {ι : Type*} (D : Finset ι) (m : ι → ℕ) :
    2 * (∑ d ∈ D, m d) ≤ (∑ d ∈ D, (m d).choose 2) + 3 * D.card ∧
      3 * (∑ d ∈ D, m d) ≤ (∑ d ∈ D, (m d).choose 2) + 6 * D.card := by
  constructor
  · calc
      _ = ∑ d ∈ D, 2 * m d := mul_sum ..
      _ ≤ ∑ d ∈ D, ((m d).choose 2 + 3) := sum_le_sum fun d _ => two_mul_le_choose_two_add (m d)
      _ = _ := by simp [sum_add_distrib, mul_comm]
  · calc
      _ = ∑ d ∈ D, 3 * m d := mul_sum ..
      _ ≤ ∑ d ∈ D, ((m d).choose 2 + 6) := sum_le_sum fun d _ => three_mul_le_choose_two_add (m d)
      _ = _ := by simp [sum_add_distrib, mul_comm]

private theorem impossible_two_unique_differences {ι : Type*} (remaining : Finset ι)
    (m : ι → ℕ) (hrep : ∑ d ∈ remaining, m d = 19)
    (hupper : (∑ d ∈ remaining, (m d).choose 2) + 4 * (remaining.card + 2) ≤ 52) : False := by
  obtain ⟨h₂, h₃⟩ := collision_lower_bounds remaining m
  rw [hrep] at h₂ h₃
  omega

private theorem impossible_three_largest_differences {ι : Type*} (remaining : Finset ι)
    (m : ι → ℕ) (hrep : ∑ d ∈ remaining, m d = 16)
    (hupper : (∑ d ∈ remaining, (m d).choose 2) + 2 + 4 * (remaining.card + 3) ≤ 51) : False := by
  obtain ⟨h₂, h₃⟩ := collision_lower_bounds remaining m
  rw [hrep] at h₂ h₃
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

end MetaMathlibExt
