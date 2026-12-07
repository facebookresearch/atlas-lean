/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.GameTheory.SingleMindedGreedyBound
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Weeks 6–7: execute the greedy scan, then bound it

Checked solutions for weeks 6 and 7. Every allocation runs the library scan over exact
rationals and is evaluated by the kernel.
-/

namespace AlgorithmicMechanismDesign.Greedy

open Finset
open Cslib.GameTheory.SingleMinded

/-! ## Week 6. Execute the greedy allocation -/

/-- Four goods; requests `{0, 1}`, `{1, 2}`, `{3}`. -/
def req : Fin 3 → Finset (Fin 4) := ![{0, 1}, {1, 2}, {3}]

/-- Bids `3`, `4`, `1`: keys `9/2`, `8`, `1`. -/
def bid : Fin 3 → ℚ := ![3, 4, 1]

/-- **Exercise 6.1 (compute).** The scan order is `1, 0, 2`; bidder `1` wins, bidder `0` meets
it at good `1` and is rejected, bidder `2` is disjoint from both and wins. -/
theorem ex6_1_scan :
    scanOrder req bid (List.finRange 3) = [1, 0, 2] ∧
      winners req bid (List.finRange 3) = [1, 2] ∧
      greedyWelfare req bid (List.finRange 3) = 5 ∧
      optWelfare req bid (List.finRange 3) = 5 := by
  decide +kernel

/-- The generic packing implementation chooses the same winner set on this nonnegative market. -/
example : Cslib.Algorithms.Lean.Approximation.GreedySetPacking.greedyPacking req bid = {1, 2} := by
  rw [← winners_finRange_toFinset_eq_greedyPacking req (show ∀ i, 0 ≤ bid i by decide +kernel),
    ex6_1_scan.2.1]
  decide

/-- Ranking by `b / √|S|` is not ranking by density `b / |S|`: `4` on `{a}` (key `16`, density
`4`) loses to `7` on `{a, b, c}` (key `49/3`, density `7/3`). -/
theorem ex6_1_sqrt_not_density :
    winners (![{0}, {0, 1, 2}] : Fin 2 → Finset (Fin 3)) (![4, 7] : Fin 2 → ℚ) [0, 1] = [1] ∧
      (7 : ℚ) / 3 < 4 / 1 := by
  decide +kernel

/-- **Exercise 6.2 (prove).** A rejected bidder has an earlier winning blocker that outranks it
(`ex6_2_blocker_is_one`: here that witness can only be bidder `1`). -/
theorem ex6_2_blocker :
    ∃ w ∈ winners req bid (List.finRange 3), ¬Disjoint (req 0) (req w) ∧ Outranks req bid w 0 :=
  have h := blocker_outranks req bid (List.finRange 3) (i := 0) (by simp)
    (by rw [(ex6_1_scan).2.1]; decide)
  let ⟨w, hw, hd, ho, _⟩ := h
  ⟨w, hw, hd, ho⟩

/-- The only winner meeting bidder `0`'s request is bidder `1`. -/
theorem ex6_2_blocker_is_one :
    ∀ w ∈ winners req bid (List.finRange 3), ¬Disjoint (req 0) (req w) → w = 1 := by
  rw [(ex6_1_scan).2.1]
  decide

theorem ex6_2_feasible : IsFeasible req (winners req bid (List.finRange 3)).toFinset :=
  isFeasible_winners req bid (List.finRange 3)

/-- **Exercise 6.3 (refute).** The highest total bid need not win: `9` on all four goods (key
`81/4`) loses to `5` on one good (key `25`). -/
theorem ex6_3_highest_bid_loses :
    winners (![univ, {0}] : Fin 2 → Finset (Fin 4)) (![9, 5] : Fin 2 → ℚ) [0, 1] = [1] := by
  decide +kernel

/-! ## Week 7. Charge the comparator -/

/-- **Exercise 7.1 (compute).** The tight family on `m = 4` goods with whole-bundle bid `2`:
optimum `4`, greedy welfare `2`, ratio exactly `2 = √4`; on `m = 9` with bid `3`, ratio `3`. -/
theorem ex7_1_tight :
    optWelfare (tightReq 4) (tightBid (2 : ℚ)) (tightOrder 4) =
        2 * greedyWelfare (tightReq 4) (tightBid (2 : ℚ)) (tightOrder 4) ∧
      greedyWelfare (tightReq 4) (tightBid (2 : ℚ)) (tightOrder 4) = 2 ∧
      optWelfare (tightReq 9) (tightBid (3 : ℚ)) (tightOrder 9) =
        3 * greedyWelfare (tightReq 9) (tightBid (3 : ℚ)) (tightOrder 9) :=
  ⟨tight_optWelfare_eq_mul (by norm_num) (by norm_num) (by norm_num),
    tight_greedyWelfare (by norm_num) (by norm_num) (by norm_num),
    tight_optWelfare_eq_mul (by norm_num) (by norm_num) (by norm_num)⟩

/-- **Exercise 7.2 (prove).** The squared bound on the week 6 market, for every feasible
comparator, over the rationals. -/
theorem ex7_2_bound {T : Finset (Fin 3)} (hfeas : IsFeasible req T) :
    welfare bid T ^ 2 ≤ Fintype.card (Fin 4) * greedyWelfare req bid (List.finRange 3) ^ 2 :=
  sq_welfare_le_card_mul_sq_greedyWelfare req bid (List.finRange 3) (fun t _ ↦ by simp) hfeas
    (by decide) (by decide)

/-- **Exercise 7.3 (refute).** No factor below `√m` works for `m = 9`: in particular not `2.9`. -/
theorem ex7_3_no_better_factor :
    ¬ optWelfare (tightReq 9) (tightBid √(9 : ℝ)) (tightOrder 9) ≤
      (29 / 10) * greedyWelfare (tightReq 9) (tightBid √(9 : ℝ)) (tightOrder 9) := by
  intro h
  have h3 := sqrt_card_le_of_tight (m := 9) (by norm_num) (by exact_mod_cast h)
  rw [show ((9 : ℕ) : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h3
  norm_num at h3

end AlgorithmicMechanismDesign.Greedy
