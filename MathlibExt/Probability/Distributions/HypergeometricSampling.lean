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

import MathlibExt.Data.Finset.PowersetCardOverlap

/-!
# Marked items in a uniform random sample

The number of marked items in a uniformly chosen fixed-size subset has the hypergeometric law.
The proof uses `Finset.card_filter_powersetCard_inter_eq_choose` to count samples with a given
number of marks by splitting each sample into its marked and unmarked parts.

## References

* C. M. Grinstead and J. L. Snell, *Introduction to Probability*, 2nd revised ed., §5.1, p. 193.
-/

@[expose] public section

open Finset
open scoped ENNReal

namespace ProbabilityTheory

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
    rw [Finset.card_filter_powersetCard_inter_eq_choose hM hk, hypergeometricReal_of_le hk,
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
