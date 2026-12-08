/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.MechanismDesign.SingleMinded
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Weeks 4–5: critical bids, then a second private coordinate

Checked solutions for weeks 4 and 5. Teaching consumer of the library: concrete rules only, all
truthfulness facts from `CriticalBid` and `SingleMinded`.
-/

namespace AlgorithmicMechanismDesign.Incentives

open Set
open MathlibExt.GameTheory.MechanismDesign

/-! ## Week 4. Recover a price from an allocation curve -/

section Week4

open CriticalBid

/-- **Exercise 4.1 (compute).** Cutoff `3`, true value `5`, reports `2`, `3`, `5`, under both
endpoint conventions `[3, ∞)` and `(3, ∞)`: utilities `0, 2, 2` and `0, 0, 2`. -/
theorem ex4_1_utilities :
    (5 * allocation (Ici 3) 2 - payment (Ici 3) 2, 5 * allocation (Ici 3) 3 - payment (Ici 3) 3,
        5 * allocation (Ici 3) 5 - payment (Ici 3) 5) = ((0 : ℝ), 2, 2) ∧
      (5 * allocation (Ioi 3) 2 - payment (Ioi 3) 2, 5 * allocation (Ioi 3) 3 - payment (Ioi 3) 3,
        5 * allocation (Ioi 3) 5 - payment (Ioi 3) 5) = ((0 : ℝ), 0, 2) := by
  norm_num [allocation, payment, cutoff, csInf_Ici, csInf_Ioi]

/-- A bidder whose *true value* is the cutoff `3` gets utility `0` under either tie policy,
although the allocations and payments at `3` differ. -/
theorem ex4_1_value_at_cutoff :
    3 * allocation (Ici 3) 3 - payment (Ici 3) 3 = (0 : ℝ) ∧
      3 * allocation (Ioi 3) 3 - payment (Ioi 3) 3 = (0 : ℝ) ∧
      (allocation (Ici 3) 3, payment (Ici 3) 3) ≠ (allocation (Ioi 3) 3, payment (Ioi 3) 3) := by
  norm_num [allocation, payment, cutoff, csInf_Ici, csInf_Ioi]

theorem ioi_three_nonneg : Ioi (3 : ℝ) ⊆ Ici 0 := fun _ h ↦ le_trans (by norm_num) (le_of_lt h)

theorem ici_three_nonneg : Ici (3 : ℝ) ⊆ Ici 0 := fun _ h ↦ le_trans (by norm_num) h

/-- **Exercise 4.2 (prove).** The critical payment is the Myerson integral payment, also at the
losing tie, where the endpoint is a single point of the allocation curve. -/
theorem ex4_2_integral_payment :
    myersonPayment (allocation (Ioi 3)) 3 = payment (Ioi 3) 3 ∧ payment (Ioi (3 : ℝ)) 3 = 0 ∧
      myersonPayment (allocation (Ici 3)) 3 = payment (Ici 3) 3 ∧ payment (Ici (3 : ℝ)) 3 = 3 := by
  refine ⟨myersonPayment_eq (IsUpperSet.Ioi 3) ioi_three_nonneg (by norm_num), ?_,
    myersonPayment_eq (IsUpperSet.Ici 3) ici_three_nonneg (by norm_num), ?_⟩ <;>
    norm_num [payment, cutoff, csInf_Ici, csInf_Ioi]

/-- Truthfulness for every true value and report, from the general theorem. -/
theorem ex4_2_truthful (v b : ℝ) :
    v * allocation (Ioi 3) b - payment (Ioi 3) b ≤ v * allocation (Ioi 3) v - payment (Ioi 3) v :=
  truthful (IsUpperSet.Ioi 3) ioi_three_nonneg v b

/-- **Exercise 4.3 (refute).** No payment rule implements "serve exactly the bids at most `3`":
Myerson monotonicity fails between the reports `1` and `4`. -/
theorem ex4_3_reverse_cutoff (p : (Fin 1 → ℝ) → Fin 1 → ℝ) :
    ¬ DSIC (fun b i ↦ if b i ≤ 3 then 1 else 0) p := by
  intro h
  have hm := myerson_monotone h 0 (fun _ ↦ 0) (by simp)
    (z := 1) (z' := 4) (by norm_num) (by norm_num) (by norm_num)
  norm_num at hm

end Week4

/-! ## Week 5. Allow a second lie -/

section Week5

open SingleMinded

/-- A posted-threshold rule: request `S` wins exactly at bids of at least `c S`. Concrete
exercise data, not a library notion. -/
def threshold (c : Finset (Fin 2) → ℝ) (S : Finset (Fin 2)) (b : ℝ) : Prop := c S ≤ b

theorem winSet_threshold {c : Finset (Fin 2) → ℝ} (hc : ∀ S, 0 ≤ c S) (S : Finset (Fin 2)) :
    winSet (threshold c) S = Ici (c S) := by
  ext b
  simp only [winSet, threshold, mem_ofPred_eq, mem_Ici]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨le_trans (hc S) h, h⟩⟩

theorem criticalPrice_threshold {c : Finset (Fin 2) → ℝ} (hc : ∀ S, 0 ≤ c S)
    (S : Finset (Fin 2)) : criticalPrice (threshold c) S = c S := by
  rw [criticalPrice, winSet_threshold hc, CriticalBid.cutoff, csInf_Ici]

/-- Reversed nested prices: `3` for `{a}`, `1` for `{a, b}`. -/
noncomputable def reversed (S : Finset (Fin 2)) : ℝ := if S = {0, 1} then 1 else 3

theorem reversed_nonneg (S : Finset (Fin 2)) : 0 ≤ reversed S := by
  unfold reversed; split_ifs <;> norm_num

theorem reversed_single : reversed {0} = 3 := by
  unfold reversed
  split_ifs with h
  · exact absurd h (by decide)
  · rfl

theorem reversed_pair : reversed {0, 1} = 1 := by
  unfold reversed
  split_ifs with h
  · rfl
  · exact absurd rfl h

theorem utility_threshold_win {c : Finset (Fin 2) → ℝ} (hc : ∀ S, 0 ≤ c S)
    {T S : Finset (Fin 2)} {v b : ℝ} (hb : c S ≤ b) (hTS : T ⊆ S) :
    utility (threshold c) T v S b = v - c S := by
  have hmem : b ∈ winSet (threshold c) S := by rw [winSet_threshold hc]; exact hb
  rw [utility, allocation_of_mem hmem, value_of_subset hTS, payment_of_mem hmem,
    criticalPrice_threshold hc]

/-- **Exercise 5.1 (compute).** True type `({a}, 5)` under the reversed prices: truthful utility
`2`, while enlarging the request to `{a, b}` wins at price `1` for utility `4`. -/
theorem ex5_1_enlargement :
    utility (threshold reversed) {0} 5 {0} 5 = 2 ∧
      utility (threshold reversed) {0} 5 {0, 1} 5 = 4 := by
  constructor
  · rw [utility_threshold_win reversed_nonneg (by rw [reversed_single]; norm_num) subset_rfl,
      reversed_single]
    norm_num
  · rw [utility_threshold_win reversed_nonneg (by rw [reversed_pair]; norm_num) (by decide),
      reversed_pair]
    norm_num

/-- Each fixed request of the reversed rule is still a truthful critical-bid rule. -/
theorem ex5_1_fixed_bundle_truthful (S : Finset (Fin 2)) (v b : ℝ) :
    v * CriticalBid.allocation (winSet (threshold reversed) S) b -
        CriticalBid.payment (winSet (threshold reversed) S) b ≤
      v * CriticalBid.allocation (winSet (threshold reversed) S) v -
        CriticalBid.payment (winSet (threshold reversed) S) v := by
  rw [winSet_threshold reversed_nonneg]
  exact CriticalBid.truthful (IsUpperSet.Ici _)
    (fun _ h ↦ le_trans (reversed_nonneg S) h) v b

theorem bidMonotone_threshold (c : Finset (Fin 2) → ℝ) : BidMonotone (threshold c) :=
  fun _ _ _ _ h hbb' ↦ le_trans h hbb'

/-- **Exercise 5.2 (prove).** Prices by request size are bundle monotone, so Theorem 9.6
applies: true type `({a, b}, 5)` cannot gain from any report. -/
theorem ex5_2_by_size (S : Finset (Fin 2)) (b : ℝ) :
    utility (threshold fun S ↦ (S.card : ℝ)) {0, 1} 5 S b ≤
      utility (threshold fun S ↦ (S.card : ℝ)) {0, 1} 5 {0, 1} 5 := by
  refine utility_le_truthful (bidMonotone_threshold _) ?_ (by decide) S b
  intro S S' b _ _ hsub h
  exact le_trans (show ((S'.card : ℕ) : ℝ) ≤ S.card from Nat.cast_le.mpr (Finset.card_le_card hsub)) h

/-- A request that misses part of the true one has true gross value zero, whatever it wins. -/
theorem ex5_2_incomparable (b : ℝ) :
    value ({0} : Finset (Fin 2)) 5 (allocation (threshold fun S ↦ (S.card : ℝ)) {1} b) = 0 :=
  value_allocation_eq_zero (by decide) (by decide)

/-- **Exercise 5.3 (refute).** Fixed-request truthfulness does not suffice: the reversed rule is
not bundle monotone, since Theorem 9.6 would forbid the profitable enlargement. -/
theorem ex5_3_not_bundleMonotone : ¬ BundleMonotone (threshold reversed) := by
  intro h
  have := utility_le_truthful (bidMonotone_threshold reversed) h
    (T := {0}) (v := 5) (by decide) {0, 1} 5
  rw [ex5_1_enlargement.1, ex5_1_enlargement.2] at this
  norm_num at this

end Week5

end AlgorithmicMechanismDesign.Incentives
