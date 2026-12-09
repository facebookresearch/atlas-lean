/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.UtilityImprovingConsumption

/-!
# Tests for utility-improving consumption

`DomainsTest.Economics.UtilityImprovingConsumption.transfer_reduces_utility`
uses `MathlibExt.Economics.UtilityImprovingConsumptionWanted.utilityImprovingConsumption_costs_more`
to show that a nonconstant two-date transfer with unchanged discounted cost strictly
reduces utility. Concrete tests transfer consumption in both directions at discount
factor `1 / 2`, with positive baseline consumption and an unchanged positive tail.

## Main results

* `DomainsTest.Economics.UtilityImprovingConsumption.transfer_reduces_utility`

## References

* D. Mookherjee and D. Ray, "Persistent inequality", Review of Economic
  Studies 70(2):369–393 (2003), https://doi.org/10.1111/1467-937X.00248, typeset
  journal article, Appendix, Lemma 3, used in the proof of Proposition 6.
-/

@[expose] public section

namespace DomainsTest.Economics.UtilityImprovingConsumption

open MathlibExt.DiscountedSum
open MathlibExt.Economics.UtilityImprovingConsumptionWanted
open scoped ContDiff

private theorem transfer_reduces_utility (u : ℝ → ℝ) (δ c a b : ℝ)
    (hu_increasing : MonotoneOn u (Set.Ici 0))
    (hu_smooth : ContDiffOn ℝ ∞ u (Set.Ici 0))
    (hu_strictConcave : StrictConcaveOn ℝ (Set.Ici 0) u)
    (hδ_pos : 0 < δ) (hδ_lt_one : δ < 1) (hc_pos : 0 < c)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hne : a ≠ c)
    (hcost : a + δ * b = c + δ * c) :
    discountedValue δ (fun n => u (if n = 0 then a else if n = 1 then b else c)) <
      discountedValue δ (fun _ => u c) := by
  let stream : ℕ → ℝ := fun n => if n = 0 then a else if n = 1 then b else c
  have hnonneg (n : ℕ) : 0 ≤ stream n := by
    dsimp [stream]
    split_ifs
    · exact ha
    · exact hb
    · exact hc_pos.le
  have hbound (n : ℕ) : stream n ≤ max a (max b c) := by
    dsimp [stream]
    split_ifs
    · exact le_max_left _ _
    · exact (le_max_left b c).trans (le_max_right _ _)
    · exact (le_max_right b c).trans (le_max_right _ _)
  have hs : Summable fun n => δ ^ n * stream n :=
    summable_discounted hδ_pos.le hδ_lt_one
      (fun n => by rw [abs_of_nonneg (hnonneg n)]; exact hbound n)
  have hc : Summable fun n : ℕ => δ ^ n * c :=
    (summable_geometric_of_lt_one hδ_pos.le hδ_lt_one).mul_right c
  have htail : (fun n => δ ^ (n + 2) * stream (n + 2)) =
      (fun n : ℕ => δ ^ (n + 2) * c) := by
    funext n
    simp [stream]
  have heq : discountedValue δ stream = discountedValue δ (fun _ => c) := by
    have hsplit := hs.sum_add_tsum_nat_add 2
    have hsplitc := hc.sum_add_tsum_nat_add 2
    rw [htail] at hsplit
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
      pow_one, one_mul] at hsplit hsplitc
    simp only [stream, ↓reduceIte, Nat.one_ne_zero] at hsplit
    change (∑' n, δ ^ n * stream n) = ∑' n : ℕ, δ ^ n * c
    linarith
  apply lt_of_not_ge
  intro hutility
  have h := utilityImprovingConsumption_costs_more u δ c stream 0 hu_increasing
    hu_smooth hu_strictConcave hδ_pos hδ_lt_one hc_pos
    (by simpa only [Nat.zero_add] using hnonneg)
    ⟨max a (max b c), by simpa only [Nat.zero_add] using hbound⟩
    ⟨0, by simpa [stream] using hne⟩
    (by simpa only [Nat.zero_add] using hutility)
  have h' : discountedValue δ (fun _ => c) < discountedValue δ stream := by
    simpa only [Nat.zero_add] using h
  exact (ne_of_lt h') heq.symm

example (u : ℝ → ℝ) (hu_increasing : MonotoneOn u (Set.Ici 0))
    (hu_smooth : ContDiffOn ℝ ∞ u (Set.Ici 0))
    (hu_strictConcave : StrictConcaveOn ℝ (Set.Ici 0) u) :
    discountedValue (1 / 2) (fun n => u (if n = 0 then 0 else if n = 1 then 3 else 1)) <
      discountedValue (1 / 2) (fun _ => u 1) := by
  exact transfer_reduces_utility u (1 / 2) 1 0 3 hu_increasing hu_smooth hu_strictConcave
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

example (u : ℝ → ℝ) (hu_increasing : MonotoneOn u (Set.Ici 0))
    (hu_smooth : ContDiffOn ℝ ∞ u (Set.Ici 0))
    (hu_strictConcave : StrictConcaveOn ℝ (Set.Ici 0) u) :
    discountedValue (1 / 2) (fun n => u (if n = 0 then 3 else if n = 1 then 0 else 2)) <
      discountedValue (1 / 2) (fun _ => u 2) := by
  exact transfer_reduces_utility u (1 / 2) 2 3 0 hu_increasing hu_smooth hu_strictConcave
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end DomainsTest.Economics.UtilityImprovingConsumption
