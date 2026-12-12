/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.CorrelationInequalities.ReimerDisjointPairCount
public import MathlibExt.Probability.CorrelationInequalities.ReimerSpecialCases
public import Mathlib.Combinatorics.SetFamily.Compression.Down
public import Mathlib.Combinatorics.SetFamily.Compression.UV

@[expose] public section

/-!
# Weighted disjoint-pair sums

For a coordinate weight `w : α → Bool → ℝ`, `fwt w S = ∏ x, w x (x ∈ S)` is the product weight of
the configuration with support `S`. This file defines the weighted counts of a family and of the
disjoint pairs of two families, and proves their one-coordinate recursions. It also records
counterexamples showing that compressing the two families separately can strictly decrease the
number of disjoint pairs.

## Main definitions

* `StatMech.fwt`, `StatMech.fwt'`: the product weight of a finset, over all coordinates and over
  all coordinates except `i`.
* `StatMech.fmarg w 𝒜 = ∑ S ∈ 𝒜, fwt w S` and `StatMech.wdpairs w 𝒜 ℬ`, the sum of
  `fwt w S * fwt w T` over disjoint pairs; `fmarg'`, `wdpairs'` omit coordinate `i`.
* `StatMech.rbyCexA`, `StatMech.rbyCexB`: the families of the counterexample.

## Main results

* `StatMech.wdpairs_le_mul`: `wdpairs w 𝒜 ℬ ≤ fmarg w 𝒜 * fmarg w ℬ` for `w ≥ 0`.
* `StatMech.fmarg_split`, `StatMech.wdpairs_fiber_recursion`: the recursions in one coordinate.
* `StatMech.wdpairs_add_member_le_mul`: the recursion with the both-contain-`i` term added back.
* `StatMech.rby_separate_compression_strictly_decreases`,
  `StatMech.rby_doubleCompress_not_subset_boxDoubled_separate`: the counterexamples.
-/

open Finset
open scoped FinsetFamily

namespace StatMech

variable {α : Type*} [DecidableEq α]

theorem rby_card_mul_four_fiber (𝒜 ℬ : Finset (Finset α)) (i : α) :
    𝒜.card * ℬ.card
      = (𝒜.nonMemberSubfamily i).card * (ℬ.nonMemberSubfamily i).card
      + (𝒜.memberSubfamily i).card * (ℬ.nonMemberSubfamily i).card
      + (𝒜.nonMemberSubfamily i).card * (ℬ.memberSubfamily i).card
      + (𝒜.memberSubfamily i).card * (ℬ.memberSubfamily i).card := by
  have hA := card_memberSubfamily_add_card_nonMemberSubfamily i 𝒜
  have hB := card_memberSubfamily_add_card_nonMemberSubfamily i ℬ
  nlinarith [hA, hB]

theorem rby_dpairsCount_add_member_le_mul (𝒜 ℬ : Finset (Finset α)) (i : α) :
    dpairsCount 𝒜 ℬ
        + (𝒜.memberSubfamily i).card * (ℬ.memberSubfamily i).card
      ≤ 𝒜.card * ℬ.card := by
  have hrec := dpairsCount_fiber_recursion 𝒜 ℬ i
  have h1 := dpairsCount_le_mul (𝒜.nonMemberSubfamily i) (ℬ.nonMemberSubfamily i)
  have h2 := dpairsCount_le_mul (𝒜.memberSubfamily i) (ℬ.nonMemberSubfamily i)
  have h3 := dpairsCount_le_mul (𝒜.nonMemberSubfamily i) (ℬ.memberSubfamily i)
  rw [hrec, rby_card_mul_four_fiber 𝒜 ℬ i]
  nlinarith [h1, h2, h3]

theorem rby_mul_sub_dpairsCount_ge_member (𝒜 ℬ : Finset (Finset α)) (i : α) :
    (𝒜.memberSubfamily i).card * (ℬ.memberSubfamily i).card
      ≤ 𝒜.card * ℬ.card - dpairsCount 𝒜 ℬ := by
  have h := rby_dpairsCount_add_member_le_mul 𝒜 ℬ i
  omega

/-- The family `{∅, {0}}` on `Fin 2`, used in the counterexamples of this file. -/
def rbyCexA : Finset (Finset (Fin 2)) := {∅, {0}}

/-- The family `{∅}` on `Fin 2`, used in the counterexamples of this file. -/
def rbyCexB : Finset (Finset (Fin 2)) := {∅}

theorem rby_downCompress_cexA : Down.compression (0 : Fin 2) rbyCexA = {∅, {0}} := by decide

theorem rby_upCompress_cexB :
    UV.compression ({0} : Finset (Fin 2)) ∅ rbyCexB = {{0}} := by decide

theorem rby_card_boxDoubled_cex : (boxDoubled rbyCexA rbyCexB).card = 2 := by
  rw [card_boxDoubled_eq_dpairsCount]; decide

theorem rby_card_boxDoubled_cex_compressed :
    (boxDoubled (Down.compression (0 : Fin 2) rbyCexA)
      (UV.compression ({0} : Finset (Fin 2)) ∅ rbyCexB)).card = 1 := by
  rw [rby_downCompress_cexA, rby_upCompress_cexB, card_boxDoubled_eq_dpairsCount]; decide

/-- Down-compressing `𝒜` and up-compressing `ℬ` at the same coordinate can strictly decrease
the number of disjoint pairs. -/
theorem rby_separate_compression_strictly_decreases :
    ∃ (𝒜 ℬ : Finset (Finset (Fin 2))) (i : Fin 2),
      (boxDoubled (Down.compression i 𝒜)
        (UV.compression ({i} : Finset (Fin 2)) ∅ ℬ)).card
        < (boxDoubled 𝒜 ℬ).card :=
  ⟨rbyCexA, rbyCexB, 0, by
    rw [rby_card_boxDoubled_cex, rby_card_boxDoubled_cex_compressed]; norm_num⟩

theorem rby_doubleCompress_not_subset_boxDoubled_separate :
    ¬ (doubleCompress (0 : Fin 2) (boxDoubled rbyCexA rbyCexB)
        ⊆ boxDoubled (Down.compression (0 : Fin 2) rbyCexA)
            (UV.compression ({0} : Finset (Fin 2)) ∅ rbyCexB)) := by
  intro hsub
  have hcard := Finset.card_le_card hsub
  rw [doubleCompress_card, rby_card_boxDoubled_cex,
    rby_card_boxDoubled_cex_compressed] at hcard
  omega

section Weighted

variable [Fintype α]

/-- The product weight `∏ x, w x (x ∈ S)` of the configuration with support `S`. -/
noncomputable def fwt (w : α → Bool → ℝ) (S : Finset α) : ℝ :=
  ∏ x, w x (decide (x ∈ S))

/-- The product weight of `S` over all coordinates except `i`. -/
noncomputable def fwt' (w : α → Bool → ℝ) (i : α) (S : Finset α) : ℝ :=
  ∏ x ∈ univ.erase i, w x (decide (x ∈ S))

lemma fwt_nonneg {w : α → Bool → ℝ} (hw : ∀ x b, 0 ≤ w x b) (S : Finset α) : 0 ≤ fwt w S :=
  Finset.prod_nonneg (fun x _ => hw x _)

lemma fwt'_nonneg {w : α → Bool → ℝ} (hw : ∀ x b, 0 ≤ w x b) (i : α) (S : Finset α) :
    0 ≤ fwt' w i S :=
  Finset.prod_nonneg (fun x _ => hw x _)

lemma fwt_of_mem (w : α → Bool → ℝ) {S : Finset α} {i : α} (hi : i ∈ S) :
    fwt w S = w i true * fwt' w i (S.erase i) := by
  unfold fwt fwt'
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  rw [decide_eq_true (by simpa using hi : i ∈ S), mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro x hx
  rw [Finset.mem_erase] at hx
  congr 1
  simp [Finset.mem_erase, hx.1]

lemma fwt_of_notMem (w : α → Bool → ℝ) {S : Finset α} {i : α} (hi : i ∉ S) :
    fwt w S = w i false * fwt' w i S := by
  unfold fwt fwt'
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  rw [decide_eq_false (by simpa using hi : i ∉ S)]
  ring

/-- The weighted number of disjoint pairs: `∑ fwt w S * fwt w T` over disjoint
`(S, T) ∈ 𝒜 × ℬ`. -/
noncomputable def wdpairs (w : α → Bool → ℝ) (𝒜 ℬ : Finset (Finset α)) : ℝ :=
  ∑ p ∈ (𝒜 ×ˢ ℬ).filter (fun p => Disjoint p.1 p.2), fwt w p.1 * fwt w p.2

/-- `wdpairs` with coordinate `i` omitted from the weights. -/
noncomputable def wdpairs' (w : α → Bool → ℝ) (i : α) (𝒜 ℬ : Finset (Finset α)) : ℝ :=
  ∑ p ∈ (𝒜 ×ˢ ℬ).filter (fun p => Disjoint p.1 p.2), fwt' w i p.1 * fwt' w i p.2

/-- The weight `∑ S ∈ 𝒜, fwt w S` of a family. -/
noncomputable def fmarg (w : α → Bool → ℝ) (𝒜 : Finset (Finset α)) : ℝ :=
  ∑ S ∈ 𝒜, fwt w S

/-- `fmarg` with coordinate `i` omitted from the weights. -/
noncomputable def fmarg' (w : α → Bool → ℝ) (i : α) (𝒜 : Finset (Finset α)) : ℝ :=
  ∑ S ∈ 𝒜, fwt' w i S

/-- For nonnegative weights, `wdpairs w 𝒜 ℬ ≤ fmarg w 𝒜 * fmarg w ℬ` (drop the disjointness
constraint). -/
theorem wdpairs_le_mul {w : α → Bool → ℝ} (hw : ∀ x b, 0 ≤ w x b) (𝒜 ℬ : Finset (Finset α)) :
    wdpairs w 𝒜 ℬ ≤ fmarg w 𝒜 * fmarg w ℬ := by
  unfold wdpairs fmarg
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
  intro p _ _
  exact mul_nonneg (fwt_nonneg hw _) (fwt_nonneg hw _)

theorem wdpairs'_le_mul {w : α → Bool → ℝ} (hw : ∀ x b, 0 ≤ w x b) (i : α)
    (𝒜 ℬ : Finset (Finset α)) :
    wdpairs' w i 𝒜 ℬ ≤ fmarg' w i 𝒜 * fmarg' w i ℬ := by
  unfold wdpairs' fmarg'
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
  intro p _ _
  exact mul_nonneg (fwt'_nonneg hw _ _) (fwt'_nonneg hw _ _)

theorem wdpairs'_nonneg {w : α → Bool → ℝ} (hw : ∀ x b, 0 ≤ w x b) (i : α)
    (𝒜 ℬ : Finset (Finset α)) : 0 ≤ wdpairs' w i 𝒜 ℬ := by
  unfold wdpairs'
  refine Finset.sum_nonneg (fun p _ => ?_)
  exact mul_nonneg (fwt'_nonneg hw _ _) (fwt'_nonneg hw _ _)

theorem fmarg_split (w : α → Bool → ℝ) (𝒜 : Finset (Finset α)) (i : α) :
    fmarg w 𝒜
      = w i true * fmarg' w i (𝒜.memberSubfamily i)
      + w i false * fmarg' w i (𝒜.nonMemberSubfamily i) := by
  classical
  unfold fmarg fmarg'
  rw [← Finset.sum_filter_add_sum_filter_not 𝒜 (fun S => i ∈ S)]
  rw [Finset.mul_sum, Finset.mul_sum]
  congr 1
  · rw [show 𝒜.memberSubfamily i = (𝒜.filter (fun S => i ∈ S)).image (fun S => S.erase i)
        from ?_]
    · rw [Finset.sum_image ?_]
      · apply Finset.sum_congr rfl
        intro S hS
        rw [Finset.mem_filter] at hS
        rw [fwt_of_mem w hS.2]
      · intro S hS T hT heq
        rw [Finset.mem_coe, Finset.mem_filter] at hS hT
        simp only [] at heq
        rw [← Finset.insert_erase hS.2, ← Finset.insert_erase hT.2, heq]
    · ext S
      simp only [Finset.mem_image, Finset.mem_filter, mem_memberSubfamily]
      constructor
      · rintro ⟨hins, hnotin⟩
        exact ⟨insert i S, ⟨hins, Finset.mem_insert_self _ _⟩, by rw [Finset.erase_insert hnotin]⟩
      · rintro ⟨T, ⟨hT, hiT⟩, rfl⟩
        rw [Finset.insert_erase hiT]
        exact ⟨hT, Finset.notMem_erase _ _⟩
  · apply Finset.sum_congr
    · ext S; simp only [Finset.mem_filter, mem_nonMemberSubfamily]
    · intro S hS
      rw [mem_nonMemberSubfamily] at hS
      rw [fwt_of_notMem w hS.2]

theorem wfiber_notMem_notMem (w : α → Bool → ℝ) (𝒜 ℬ : Finset (Finset α)) (i : α) :
    (∑ p ∈ (((𝒜 ×ˢ ℬ).filter (fun p => Disjoint p.1 p.2)).filter
              (fun p => i ∉ p.1 ∧ i ∉ p.2)), fwt w p.1 * fwt w p.2)
    = w i false * w i false * wdpairs' w i (𝒜.nonMemberSubfamily i) (ℬ.nonMemberSubfamily i) := by
  classical
  unfold wdpairs'
  rw [Finset.mul_sum]
  apply Finset.sum_nbij' (fun p => p) (fun p => p)
  · rintro ⟨S, T⟩ hp
    simp only [Finset.mem_filter, mem_product, mem_nonMemberSubfamily] at hp ⊢
    obtain ⟨⟨⟨hS, hT⟩, hd⟩, hi1, hi2⟩ := hp
    exact ⟨⟨⟨hS, hi1⟩, hT, hi2⟩, hd⟩
  · rintro ⟨S, T⟩ hp
    simp only [Finset.mem_filter, mem_product, mem_nonMemberSubfamily] at hp ⊢
    obtain ⟨⟨⟨hS, hi1⟩, hT, hi2⟩, hd⟩ := hp
    exact ⟨⟨⟨hS, hT⟩, hd⟩, hi1, hi2⟩
  · intro p _; rfl
  · intro p _; rfl
  · rintro ⟨S, T⟩ hp
    simp only [Finset.mem_filter, mem_product] at hp
    obtain ⟨_, hi1, hi2⟩ := hp
    rw [fwt_of_notMem w hi1, fwt_of_notMem w hi2]; ring

omit [Fintype α] in
/-- For `α` with decidable equality and `F` with values in an additive commutative monoid `M`,
inserting `i` into the first coordinate is a bijection from the disjoint pairs of
`𝒜.memberSubfamily i × ℬ.nonMemberSubfamily i` onto the disjoint pairs of `𝒜 × ℬ` whose first
coordinate contains `i`, so the sum of `F` over the original pairs equals the sum of
`fun p => F (insert i p.1, p.2)` over the subfamily pairs. -/
private lemma sum_disjoint_pairs_mem_fst {M : Type*} [AddCommMonoid M]
    (F : Finset α × Finset α → M) (𝒜 ℬ : Finset (Finset α)) (i : α) :
    ∑ p ∈ ((𝒜.filter (i ∈ ·)) ×ˢ ℬ).filter (fun p => Disjoint p.1 p.2), F p
      = ∑ p ∈ (𝒜.memberSubfamily i ×ˢ ℬ.nonMemberSubfamily i).filter
          (fun p => Disjoint p.1 p.2), F (insert i p.1, p.2) := by
  apply Finset.sum_nbij' (fun p => (p.1.erase i, p.2)) (fun p => (insert i p.1, p.2))
  · rintro ⟨S, T⟩ hp
    simp only [Finset.mem_filter, mem_product, mem_memberSubfamily, mem_nonMemberSubfamily] at hp ⊢
    obtain ⟨⟨⟨hS, hi⟩, hT⟩, hd⟩ := hp
    rw [insert_erase hi]
    exact ⟨⟨⟨hS, notMem_erase _ _⟩, hT, Finset.disjoint_left.mp hd hi⟩,
      hd.mono_left (erase_subset _ _)⟩
  · rintro ⟨S, T⟩ hp
    simp only [Finset.mem_filter, mem_product, mem_memberSubfamily, mem_nonMemberSubfamily] at hp ⊢
    obtain ⟨⟨⟨hS, hiS⟩, hT, hiT⟩, hd⟩ := hp
    exact ⟨⟨⟨hS, mem_insert_self _ _⟩, hT⟩, Finset.disjoint_insert_left.mpr ⟨hiT, hd⟩⟩
  · rintro ⟨S, T⟩ hp
    simp only [Finset.mem_filter, mem_product] at hp
    rw [insert_erase hp.1.1.2]
  · rintro ⟨S, T⟩ hp
    simp only [Finset.mem_filter, mem_product, mem_memberSubfamily] at hp
    rw [erase_insert hp.1.1.2]
  · rintro ⟨S, T⟩ hp
    simp only [Finset.mem_filter, mem_product] at hp
    rw [insert_erase hp.1.1.2]

theorem wfiber_mem_fst (w : α → Bool → ℝ) (𝒜 ℬ : Finset (Finset α)) (i : α) :
    (∑ p ∈ (((𝒜 ×ˢ ℬ).filter (fun p => Disjoint p.1 p.2)).filter (fun p => i ∈ p.1)),
      fwt w p.1 * fwt w p.2)
    = w i true * w i false * wdpairs' w i (𝒜.memberSubfamily i) (ℬ.nonMemberSubfamily i) := by
  classical
  unfold wdpairs'
  rw [filter_comm, filter_product_left (i ∈ ·), sum_disjoint_pairs_mem_fst, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  simp only [Finset.mem_filter, mem_product, mem_memberSubfamily, mem_nonMemberSubfamily] at hp
  rw [fwt_of_mem w (mem_insert_self i p.1), erase_insert hp.1.1.2, fwt_of_notMem w hp.1.2.2]
  ring

omit [Fintype α] in
/-- For `α` with decidable equality and `F` with values in an additive commutative monoid `M`,
swapping coordinates turns the sum of `F` over the disjoint pairs of `𝒜 × ℬ` into the sum of
`F ∘ Prod.swap` over the disjoint pairs of `ℬ × 𝒜`. -/
private lemma sum_disjoint_pairs_swap {M : Type*} [AddCommMonoid M]
    (F : Finset α × Finset α → M) (𝒜 ℬ : Finset (Finset α)) :
    ∑ p ∈ (𝒜 ×ˢ ℬ).filter (fun p => Disjoint p.1 p.2), F p
      = ∑ p ∈ (ℬ ×ˢ 𝒜).filter (fun p => Disjoint p.1 p.2), F p.swap :=
  Finset.sum_equiv (Equiv.prodComm _ _)
    (by rintro ⟨S, T⟩; simp [and_comm, disjoint_comm]) (fun _ _ => rfl)

theorem wfiber_notMem_mem (w : α → Bool → ℝ) (𝒜 ℬ : Finset (Finset α)) (i : α) :
    (∑ p ∈ (((𝒜 ×ˢ ℬ).filter (fun p => Disjoint p.1 p.2)).filter
              (fun p => i ∉ p.1 ∧ i ∈ p.2)), fwt w p.1 * fwt w p.2)
    = w i false * w i true * wdpairs' w i (𝒜.nonMemberSubfamily i) (ℬ.memberSubfamily i) := by
  classical
  unfold wdpairs'
  have hfilter :
      ((𝒜 ×ˢ ℬ).filter (fun p => Disjoint p.1 p.2)).filter (fun p => i ∉ p.1 ∧ i ∈ p.2)
        = ((𝒜 ×ˢ ℬ).filter (fun p => Disjoint p.1 p.2)).filter (fun p => i ∈ p.2) :=
    Finset.filter_congr fun p hp =>
      and_iff_right_of_imp fun hi2 => Finset.disjoint_right.mp (mem_filter.mp hp).2 hi2
  rw [hfilter, filter_comm, filter_product_right (i ∈ ·), sum_disjoint_pairs_swap,
    sum_disjoint_pairs_mem_fst, sum_disjoint_pairs_swap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  simp only [Finset.mem_filter, mem_product, mem_memberSubfamily, mem_nonMemberSubfamily] at hp
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [fwt_of_notMem w hp.1.1.2, fwt_of_mem w (mem_insert_self i p.2), erase_insert hp.1.2.2]
  ring

theorem wdpairs_fiber_recursion (w : α → Bool → ℝ) (𝒜 ℬ : Finset (Finset α)) (i : α) :
    wdpairs w 𝒜 ℬ
      = w i false * w i false * wdpairs' w i (𝒜.nonMemberSubfamily i) (ℬ.nonMemberSubfamily i)
      + w i true * w i false * wdpairs' w i (𝒜.memberSubfamily i) (ℬ.nonMemberSubfamily i)
      + w i false * w i true * wdpairs' w i (𝒜.nonMemberSubfamily i) (ℬ.memberSubfamily i) := by
  classical
  unfold wdpairs
  set D := (𝒜 ×ˢ ℬ).filter (fun p => Disjoint p.1 p.2) with hD
  have hsplit1 :
      (∑ p ∈ D.filter (fun p => i ∈ p.1), fwt w p.1 * fwt w p.2)
        + (∑ p ∈ D.filter (fun p => i ∉ p.1), fwt w p.1 * fwt w p.2)
      = ∑ p ∈ D, fwt w p.1 * fwt w p.2 :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have hsplit2 :
      (∑ p ∈ (D.filter (fun p => i ∉ p.1)).filter (fun p => i ∈ p.2), fwt w p.1 * fwt w p.2)
        + (∑ p ∈ (D.filter (fun p => i ∉ p.1)).filter (fun p => i ∉ p.2), fwt w p.1 * fwt w p.2)
      = ∑ p ∈ D.filter (fun p => i ∉ p.1), fwt w p.1 * fwt w p.2 :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have e1 : (D.filter (fun p => i ∉ p.1)).filter (fun p => i ∈ p.2)
          = D.filter (fun p => i ∉ p.1 ∧ i ∈ p.2) := by rw [Finset.filter_filter]
  have e2 : (D.filter (fun p => i ∉ p.1)).filter (fun p => i ∉ p.2)
          = D.filter (fun p => i ∉ p.1 ∧ i ∉ p.2) := by rw [Finset.filter_filter]
  rw [e1, e2] at hsplit2
  rw [← hsplit1, ← hsplit2]
  rw [wfiber_mem_fst w 𝒜 ℬ i, wfiber_notMem_mem w 𝒜 ℬ i, wfiber_notMem_notMem w 𝒜 ℬ i]
  ring

theorem wdpairs_add_member_le_mul {w : α → Bool → ℝ} (hw : ∀ x b, 0 ≤ w x b)
    (𝒜 ℬ : Finset (Finset α)) (i : α) :
    wdpairs w 𝒜 ℬ
        + w i true * w i true
            * wdpairs' w i (𝒜.memberSubfamily i) (ℬ.memberSubfamily i)
      ≤ fmarg w 𝒜 * fmarg w ℬ := by
  have hrec := wdpairs_fiber_recursion w 𝒜 ℬ i
  have hA := fmarg_split w 𝒜 i
  have hB := fmarg_split w ℬ i
  have hNN := wdpairs'_le_mul hw i (𝒜.nonMemberSubfamily i) (ℬ.nonMemberSubfamily i)
  have hMN := wdpairs'_le_mul hw i (𝒜.memberSubfamily i) (ℬ.nonMemberSubfamily i)
  have hNM := wdpairs'_le_mul hw i (𝒜.nonMemberSubfamily i) (ℬ.memberSubfamily i)
  have hMM := wdpairs'_le_mul hw i (𝒜.memberSubfamily i) (ℬ.memberSubfamily i)
  set w0 := w i false
  set w1 := w i true
  set Am := fmarg' w i (𝒜.memberSubfamily i)
  set An := fmarg' w i (𝒜.nonMemberSubfamily i)
  set Bm := fmarg' w i (ℬ.memberSubfamily i)
  set Bn := fmarg' w i (ℬ.nonMemberSubfamily i)
  have hw0 : 0 ≤ w0 := hw i false
  have hw1 : 0 ≤ w1 := hw i true
  have hMMnn := wdpairs'_nonneg hw i (𝒜.memberSubfamily i) (ℬ.memberSubfamily i)
  rw [hrec, hA, hB]
  nlinarith [hNN, hMN, hNM, hMM, hMMnn, mul_nonneg hw0 hw0, mul_nonneg hw1 hw0,
    mul_nonneg hw0 hw1, mul_nonneg hw1 hw1]

end Weighted

end StatMech
