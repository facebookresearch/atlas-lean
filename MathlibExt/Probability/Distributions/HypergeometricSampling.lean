/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.Hypergeometric
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
public import Mathlib.Data.Finset.Powerset

import Mathlib.Data.Finset.Prod

/-!
# Marked items in a uniform random sample

The number of marked items in a uniformly chosen fixed-size subset has the hypergeometric law.
The proof counts samples with a given number of marks by splitting each sample into its marked
and unmarked parts.

## References

* C. M. Grinstead and J. L. Snell, *Introduction to Probability*, 2nd revised ed., §5.1, p. 193.
-/

@[expose] public section

open Finset
open scoped ENNReal

namespace ProbabilityTheory

private lemma card_filter_powersetCard_card_inter {α : Type*} [DecidableEq α]
    {P M : Finset α} (hM : M ⊆ P) {n k : ℕ} (hk : k ≤ n) :
    ((P.powersetCard n).filter fun S ↦ (S ∩ M).card = k).card =
      M.card.choose k * (P.card - M.card).choose (n - k) := by
  rw [← card_sdiff_of_subset hM, ← card_powersetCard k M,
    ← card_powersetCard (n - k) (P \ M), ← card_product]
  have inter_union {A B : Finset α} (hA : A ⊆ M) (hB : B ⊆ P \ M) :
      (A ∪ B) ∩ M = A := by
    rw [union_inter_distrib_right, inter_eq_left.mpr hA,
      disjoint_iff_inter_eq_empty.mp (subset_sdiff.mp hB).2, union_empty]
  refine card_nbij' (fun S ↦ (S ∩ M, S \ M)) (fun p ↦ p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · intro S hS
    obtain ⟨hS, hcard⟩ := mem_filter.mp hS
    obtain ⟨hSP, hSn⟩ := mem_powersetCard.mp hS
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right, hcard⟩,
      mem_powersetCard.mpr ⟨sdiff_subset_sdiff_left M hSP, by
        rw [card_sdiff, inter_comm, hcard, hSn]⟩⟩
  · intro p hp
    obtain ⟨hA, hB⟩ := mem_product.mp hp
    obtain ⟨hAM, hAk⟩ := mem_powersetCard.mp hA
    obtain ⟨hBM, hBk⟩ := mem_powersetCard.mp hB
    have hAB : Disjoint p.1 p.2 := (subset_sdiff.mp hBM).2.symm.mono_left hAM
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
    · exact union_subset (hAM.trans hM) (hBM.trans sdiff_subset)
    · rw [card_union_of_disjoint hAB, hAk, hBk, Nat.add_sub_of_le hk]
    · rw [inter_union hAM hBM, hAk]
  · intro S _
    change (S ∩ M) ∪ (S \ M) = S
    rw [union_comm, sdiff_union_inter]
  · intro p hp
    obtain ⟨hA, hB⟩ := mem_product.mp hp
    have hAM := (mem_powersetCard.mp hA).1
    have hBM := (mem_powersetCard.mp hB).1
    refine Prod.ext (inter_union hAM hBM) ?_
    change (p.1 ∪ p.2) \ M = p.2
    rw [union_sdiff_distrib, sdiff_eq_empty_iff_subset.mpr hAM,
      sdiff_eq_left.mpr (subset_sdiff.mp hBM).2, empty_union]

private lemma map_uniformFinset_apply_eq_card_filter {α β : Type*} [DecidableEq β]
    (s : Finset α) (hs : s.Nonempty) (f : α → β) (b : β) :
    ((PMF.uniformFinset s hs).map f) b = ((s.filter fun a ↦ f a = b).card : ℝ≥0∞) / s.card := by
  classical
  rw [PMF.map_apply, tsum_eq_sum (s := s)]
  · rw [div_eq_mul_inv, ← nsmul_eq_mul, ← sum_const, sum_filter]
    refine sum_congr rfl fun a ha ↦ ?_
    rw [PMF.uniformFinset_apply_of_mem hs ha]
    by_cases h : f a = b <;> simp [h, eq_comm (a := b)]
  · intro a ha
    simp [PMF.uniformFinset_apply, ha]

/-- Let `M` be the marked subset of a finite population `P`. If `S` is uniformly sampled from the
`n`-element subsets of `P`, then `(S ∩ M).card` has the hypergeometric distribution with population
size `P.card`, `M.card` marked items, and `n` draws. The law assigns zero mass to any count `k`
with `n < k`, `M.card < k`, or `P.card - M.card < n - k`. -/
theorem map_uniformFinset_powersetCard_card_inter {α : Type*} [DecidableEq α]
    {P M : Finset α} (hM : M ⊆ P) {n : ℕ} (hn : n ≤ P.card) :
    (PMF.uniformFinset (P.powersetCard n) (powersetCard_nonempty.mpr hn)).map
        (fun S ↦ (S ∩ M).card) = hypergeometric P.card M.card n (card_le_card hM) hn := by
  ext k
  rw [map_uniformFinset_apply_eq_card_filter, hypergeometric_apply, card_powersetCard]
  by_cases hk : k ≤ n
  · have hpos : (0 : ℝ) < P.card.choose n := by exact_mod_cast Nat.choose_pos hn
    rw [card_filter_powersetCard_card_inter hM hk, hypergeometricReal_of_le hk,
      ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    simp only [Nat.cast_mul, ENNReal.ofReal_natCast]
  · have hempty : (P.powersetCard n).filter (fun S ↦ (S ∩ M).card = k) = ∅ := by
      refine eq_empty_of_forall_notMem fun S hS ↦ ?_
      obtain ⟨hSn, hSk⟩ := mem_filter.mp hS
      have hle : (S ∩ M).card ≤ S.card := card_le_card inter_subset_left
      rw [hSk, (mem_powersetCard.mp hSn).2] at hle
      exact hk hle
    simp [hempty, hypergeometricReal_of_lt (lt_of_not_ge hk)]

end ProbabilityTheory
