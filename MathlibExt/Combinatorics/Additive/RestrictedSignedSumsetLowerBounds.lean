/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Additive.RestrictedSignedSumset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lower bounds for restricted signed sumsets of nonnegative integers

When $|A| = h$, the restricted signed $h$-fold sumset of $A$ is an affine image of the set of
subset sums of $A$, and $m$ distinct positive integers have at least $m(m+1)/2 + 1$ subset sums.
Each further element, adjoined as a new maximum, adds at least $2h$ signed sums.
-/

open Finset

namespace MetaMathlibExt

namespace card_restrictedSignedSumset_general_lower_bounds

/-- The set of sums of the subsets of a finite set of integers. -/
private def subsetSums (B : Finset ℤ) : Finset ℤ :=
  B.powerset.image fun N => ∑ x ∈ N, x

/-- A set of $m$ positive integers has at least $m(m+1)/2 + 1$ distinct subset sums. -/
private theorem card_subsetSums_ge (B : Finset ℤ) (hB : ∀ x ∈ B, 0 < x) :
    (B.card : ℤ) * (B.card + 1) + 2 ≤ 2 * ((subsetSums B).card : ℤ) := by
  induction B using Finset.induction_on_max with
  | empty => simp [subsetSums]
  | insert a s hlt ih =>
    have has : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have hs (x : ℤ) (hx : x ∈ s) : 0 < x := hB x (mem_insert_of_mem hx)
    have ha : 0 < a := hB a (mem_insert_self a s)
    have hold := ih hs
    let S := ∑ y ∈ s, y
    let T := (insert 0 s).image fun x => S + a - x
    have hsub : subsetSums s ⊆ subsetSums (insert a s) := by
      intro y hy
      obtain ⟨N, hN, rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨N, mem_powerset.mpr ((mem_powerset.mp hN).trans (subset_insert _ _)),
        rfl⟩
    have hle {y : ℤ} (hy : y ∈ subsetSums s) : y ≤ S := by
      obtain ⟨N, hN, rfl⟩ := mem_image.mp hy
      exact sum_le_sum_of_subset_of_nonneg (mem_powerset.mp hN) fun x hx _ => (hs x hx).le
    have hT {y : ℤ} (hy : y ∈ T) : y ∈ subsetSums (insert a s) ∧ S < y := by
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      rcases mem_insert.mp hx with rfl | hx
      · refine ⟨mem_image.mpr ⟨insert a s, mem_powerset.mpr subset_rfl, ?_⟩, by omega⟩
        rw [sum_insert has]
        omega
      · have hxa := hlt x hx
        have hne : a ∉ s.erase x := fun h => has (mem_of_mem_erase h)
        refine ⟨mem_image.mpr ⟨insert a (s.erase x), mem_powerset.mpr
          (insert_subset_insert _ (erase_subset _ _)), ?_⟩, by omega⟩
        rw [sum_insert hne]
        have := sum_erase_add s (fun y => y) hx
        omega
    have h0 : (0 : ℤ) ∉ s := fun h => lt_irrefl 0 (hs 0 h)
    have hTcard : T.card = s.card + 1 := by
      rw [card_image_of_injective _ fun x y hxy => by simpa using hxy, card_insert_of_notMem h0]
    have hdisj : Disjoint (subsetSums s) T := disjoint_left.mpr fun y hy hyT => by
      have := hle hy
      have := (hT hyT).2
      omega
    have hunion : subsetSums s ∪ T ⊆ subsetSums (insert a s) :=
      union_subset hsub fun y hy => (hT hy).1
    have hgrow := card_le_card hunion
    rw [card_union_of_disjoint hdisj, hTcard] at hgrow
    rw [card_insert_of_notMem has]
    have hgrowZ : ((subsetSums s).card : ℤ) + s.card + 1 ≤ (subsetSums (insert a s)).card := by
      exact_mod_cast hgrow
    push_cast
    nlinarith only [hold, hgrowZ]

/-- When $|A| = h$, the restricted signed $h$-fold sumset of $A$ has as many elements as the set
of subset sums of $A$. -/
private theorem card_restrictedSignedSumset_self (A : Finset ℤ) :
    (restrictedSignedSumset A.card A).card = (subsetSums A).card := by
  have he : restrictedSignedSumset A.card A =
      (subsetSums A).image fun t => ∑ x ∈ A, x - 2 * t := by
    ext y
    simp only [restrictedSignedSumset, subsetSums, mem_image, mem_sigma, mem_powersetCard,
      mem_powerset]
    constructor
    · rintro ⟨⟨B, N⟩, ⟨⟨hBA, hB⟩, hNB⟩, rfl⟩
      obtain rfl : B = A := eq_of_subset_of_card_le hBA hB.ge
      exact ⟨∑ x ∈ N, x, ⟨N, hNB, rfl⟩, rfl⟩
    · rintro ⟨t, ⟨N, hN, rfl⟩, rfl⟩
      exact ⟨⟨A, N⟩, ⟨⟨subset_rfl, rfl⟩, hN⟩, rfl⟩
  rw [he, card_image_of_injective _ fun s t hst => by omega]

/-- Removing zero from a set of integers leaves its subset sums unchanged. -/
private theorem subsetSums_erase_zero (A : Finset ℤ) : subsetSums (A.erase 0) = subsetSums A := by
  ext y
  simp only [subsetSums, mem_image, mem_powerset]
  constructor
  · rintro ⟨N, hN, rfl⟩
    exact ⟨N, hN.trans (erase_subset _ _), rfl⟩
  · rintro ⟨N, hN, rfl⟩
    exact ⟨N.erase 0, erase_subset_erase _ hN, sum_erase _ rfl⟩

/-- The bound when $|A| = h$: there are at least $h(h+1)/2 + 1$ signed sums, or $h(h-1)/2 + 1$
when $0 \in A$. -/
private theorem base (A : Finset ℤ) (hA : ∀ a ∈ A, 0 ≤ a) :
    (A.card : ℤ) * (A.card + 1) + 2 - (if 0 ∈ A then 2 * (A.card : ℤ) else 0) ≤
      2 * ((restrictedSignedSumset A.card A).card : ℤ) := by
  rw [card_restrictedSignedSumset_self]
  by_cases h0 : 0 ∈ A
  · have hpos (x : ℤ) (hx : x ∈ A.erase 0) : 0 < x :=
      lt_of_le_of_ne (hA x (mem_of_mem_erase hx)) (ne_of_mem_erase hx).symm
    have h := card_subsetSums_ge _ hpos
    rw [subsetSums_erase_zero] at h
    have hc := card_erase_add_one h0
    rw [← hc]
    simp only [h0, ↓reduceIte]
    push_cast
    nlinarith only [h]
  · have hpos (x : ℤ) (hx : x ∈ A) : 0 < x :=
      lt_of_le_of_ne (hA x hx) fun he => h0 (he ▸ hx)
    simp only [h0, ↓reduceIte, sub_zero]
    exact card_subsetSums_ge A hpos

/-- The bound for every $A$ with $|A| \ge h$, by adjoining the elements above the $h$ smallest
one at a time. -/
private theorem bound (h : ℕ) (hh : 0 < h) (A : Finset ℤ) (hA : ∀ a ∈ A, 0 ≤ a)
    (hk : h ≤ A.card) :
    4 * ((h : ℤ) * A.card - (h : ℤ) ^ 2) + (h : ℤ) * (h + 1) + 2 -
        (if 0 ∈ A then 2 * (h : ℤ) else 0) ≤
      2 * ((restrictedSignedSumset h A).card : ℤ) := by
  induction A using Finset.induction_on_max with
  | empty => simp at hk; omega
  | insert a s hlt ih =>
    have has : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have hs (x : ℤ) (hx : x ∈ s) : 0 ≤ x := hA x (mem_insert_of_mem hx)
    rw [card_insert_of_notMem has] at hk ⊢
    by_cases hsk : h ≤ s.card
    · have hold := ih hs hsk
      obtain ⟨t, hts, htc⟩ := exists_subset_card_eq hsk
      have hne : (restrictedSignedSumset h s).Nonempty :=
        ⟨∑ x ∈ t, x - 2 * ∑ x ∈ (∅ : Finset ℤ), x, mem_image.mpr ⟨⟨t, ∅⟩,
          mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨hts, htc⟩, mem_powerset.mpr (empty_subset _)⟩, rfl⟩⟩
      have hgrow := card_restrictedSignedSumset_insert hs hlt hne
      have hgrowZ : ((restrictedSignedSumset h s).card : ℤ) + 2 * h ≤
          (restrictedSignedSumset h (insert a s)).card := by exact_mod_cast hgrow
      obtain ⟨x, hx⟩ : s.Nonempty := card_pos.mp (by omega)
      have ha0 : a ≠ 0 := fun he => by
        have := hlt x hx
        have := hs x hx
        omega
      have hmem : (0 ∈ insert a s) ↔ 0 ∈ s := by
        simp only [mem_insert, or_iff_right_iff_imp]
        exact fun he => (ha0 he.symm).elim
      simp only [hmem]
      split_ifs at hold ⊢ <;> push_cast <;> nlinarith only [hold, hgrowZ]
    · have hc : (insert a s).card = h := by rw [card_insert_of_notMem has]; omega
      have hb := base (insert a s) hA
      rw [hc] at hb
      have hc' : (s.card : ℤ) + 1 = h := by exact_mod_cast (show s.card + 1 = h by omega)
      rw [show ((s.card + 1 : ℕ) : ℤ) = h by exact_mod_cast (show s.card + 1 = h by omega)]
      split_ifs at hb ⊢ <;> nlinarith only [hb]

end card_restrictedSignedSumset_general_lower_bounds

open card_restrictedSignedSumset_general_lower_bounds

/-- **Lower bounds for restricted signed sumsets of nonnegative integers.** Let $h$ and $k$ be
integers with $1 \le h \le k$, let $A$ be a set of $k$ nonnegative integers, and write
$h^{\wedge}_{\pm} A$ for the restricted signed $h$-fold sumset of $A$. If $0 \notin A$, then
$2|h^{\wedge}_{\pm} A| \ge 4(hk - h^2) + h(h+1) + 2$; if $0 \in A$, then
$2|h^{\wedge}_{\pm} A| \ge 4(hk - h^2) + h(h-1) + 2$.

The source states these bounds divided by $2$. Its remark that they are optimal for
$h = 1$, $h = 2$ and $h = k$ is not formalized.

Source: Mohan, Raj Kumar Mistri, Ram Krishna Pandey, *Some Direct and Inverse Problems for the
Restricted Signed Sumset in the Set of Integers*, INTEGERS 24 (2024), Article A81, Theorem 1. -/
public theorem card_restrictedSignedSumset_general_lower_bounds
    (h k : ℕ) (A : Finset ℤ) (hh : 0 < h) (hk : h ≤ k) (hcard : A.card = k)
    (hnonneg : ∀ a ∈ A, 0 ≤ a) :
    (0 ∉ A →
      2 * ((restrictedSignedSumset h A).card : ℤ) ≥
        4 * ((h : ℤ) * k - (h : ℤ) ^ 2) + (h : ℤ) * (h + 1) + 2) ∧
    (0 ∈ A →
      2 * ((restrictedSignedSumset h A).card : ℤ) ≥
        4 * ((h : ℤ) * k - (h : ℤ) ^ 2) + (h : ℤ) * (h - 1) + 2) := by
  subst hcard
  have hb := bound h hh A hnonneg hk
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · simp only [h0, ↓reduceIte, sub_zero] at hb
    exact hb
  · simp only [h0, ↓reduceIte] at hb
    linarith

end MetaMathlibExt
