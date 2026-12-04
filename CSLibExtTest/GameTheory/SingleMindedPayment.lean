/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.GameTheory.SingleMindedPayment
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Tests for greedy critical prices, run through the actual greedy scan. -/

namespace CSLibExtTest.GameTheory.SingleMindedPayment

open Function Finset
open scoped List
open Cslib.GameTheory.SingleMinded

/-! ### Two goods `a = 0`, `b = 1`: bid `6` on `{a, b}` against `4` on `{a}` and `4` on `{b}` -/

private def req : Fin 3 → Finset (Fin 2) := ![{0, 1}, {0}, {1}]

private def bid : Fin 3 → ℝ := ![6, 4, 4]

private def order : List (Fin 3) := [0, 1, 2]

private theorem order_nodup : order.Nodup := by decide

private theorem card_req0 : (req 0).card = 2 := by decide
private theorem card_req1 : (req 1).card = 1 := by decide
private theorem card_req2 : (req 2).card = 1 := by decide

private theorem sqrt_two_gt : (5 : ℝ) / 4 < √2 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

private theorem sqrt_two_lt : √2 < (3 : ℝ) / 2 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

private theorem outranks01 : Outranks req bid 0 1 := by
  simp only [Outranks, rankKey, card_req0, card_req1]
  norm_num [bid]

private theorem outranks12 : Outranks req bid 1 2 := by
  simp only [Outranks, rankKey, card_req1, card_req2]
  norm_num [bid]

/-- Scores `6 / √2 = 3√2 > 4 = 4`: the scan order is the fixed order. -/
private theorem scanOrder_eq : scanOrder req bid order = [0, 1, 2] := by
  simp [scanOrder, rankInsert, order, outranks01,
    outranks12]

/-- The whole bundle wins; both singletons lose. -/
theorem winners_eq : winners req bid order = [0] := by
  rw [winners, scanOrder_eq]
  decide

/-- Reported (and true) welfare of the greedy outcome is `6`. -/
example : greedyWelfare req bid order = 6 := by
  rw [greedyWelfare, winners_eq]
  simp [welfare, bid]

/-- The two singletons are feasible together with welfare `8`. -/
example : IsFeasible req {1, 2} ∧ welfare bid {1, 2} = 8 := by
  refine ⟨by decide, ?_⟩
  simp [welfare, bid]
  norm_num

/-- `OPT = 8`: no feasible set beats the two singletons. -/
theorem welfare_le_eight {S : Finset (Fin 3)} (hS : IsFeasible req S) : welfare bid S ≤ 8 := by
  have hnn : ∀ j, 0 ≤ bid j := by intro j; fin_cases j <;> norm_num [bid]
  by_cases h0 : (0 : Fin 3) ∈ S
  · have hsub : S ⊆ {0} := by
      intro j hj
      by_contra hne
      have hj0 : j ≠ 0 := by simpa using hne
      have hd := hS 0 h0 j hj hj0.symm
      fin_cases j
      · exact hj0 rfl
      · exact absurd hd (by decide)
      · exact absurd hd (by decide)
    calc welfare bid S ≤ welfare bid {0} :=
          sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ hnn j
      _ ≤ 8 := by simp [welfare, bid]; norm_num
  · have hsub : S ⊆ {1, 2} := by
      intro j hj
      fin_cases j
      · exact absurd hj h0
      · simp
      · simp
    calc welfare bid S ≤ welfare bid {1, 2} :=
          sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ hnn j
      _ = 8 := by simp [welfare, bid]; norm_num
      _ ≤ 8 := le_rfl

/-- Removal run: without the whole bundle, both singletons win. -/
private theorem winners_erase : winners req bid (order.erase 0) = [1, 2] := by
  have hs : scanOrder req bid (order.erase 0) = [1, 2] := by
    simp [scanOrder, rankInsert, order, outranks12]
  rw [winners, hs]
  decide

private theorem blockers_eq : blockers req bid order 0 {0, 1} = [1, 2] := by
  rw [blockers, winners_erase]
  decide

private theorem score1 : score req bid 1 = 4 := by simp [score, card_req1, bid]
private theorem score2 : score req bid 2 = 4 := by simp [score, card_req2, bid]

private theorem blockerScore_eq : blockerScore (score req bid) [1, 2] = 4 := by
  simp [blockerScore, score1, score2]

/-- The critical price of the whole bundle is `4 √2`, the singleton score `4` times `√2`. -/
theorem losPrice_eq : losPrice req bid order 0 {0, 1} = 4 * √2 := by
  rw [losPrice, price, blockers_eq, blockerScore_eq]
  norm_num

/-- The winner pays `4 √2`, not the displaced welfare `8`. -/
example : losPayment req bid order 0 = 4 * √2 := by
  have h : (0 : Fin 3) ∈ winners req bid order := by rw [winners_eq]; simp
  simp only [losPayment, h, ↓reduceIte]
  exact losPrice_eq

/-- At equality `4 √2` the score ties at `4` and the fixed priority gives the bundle the win. -/
example : (0 : Fin 3) ∈ winners (update req 0 {0, 1}) (update bid 0 (4 * √2)) order := by
  rw [← losPrice_eq]
  refine (losPrice_mem_winners_iff order_nodup (by decide) (by decide)).mpr ?_
  intro j hj _
  rw [blockers_eq] at hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl <;> (unfold Precedes order; decide)

/-- Reporting `5 < 4 √2` loses. -/
theorem lose_at_five : (0 : Fin 3) ∉ winners (update req 0 {0, 1}) (update bid 0 5) order :=
  notMem_winners_of_lt_losPrice order_nodup (by decide) (by decide) (by norm_num)
    (by rw [losPrice_eq]; linarith [sqrt_two_gt])

/-- Reporting `7 > 4 √2` still wins, at the same price. -/
example : (0 : Fin 3) ∈ winners (update req 0 {0, 1}) (update bid 0 7) order ∧
    losPayment (update req 0 {0, 1}) (update bid 0 7) order 0 = 4 * √2 := by
  have h : (0 : Fin 3) ∈ winners (update req 0 {0, 1}) (update bid 0 7) order :=
    mem_winners_of_losPrice_lt order_nodup (by decide) (by decide)
      (by rw [losPrice_eq]; linarith [sqrt_two_lt])
  refine ⟨h, ?_⟩
  simp only [losPayment, h, ↓reduceIte, update_self, losPrice_update order_nodup]
  exact losPrice_eq

private theorem update_self_req : update req 0 {0, 1} = req := by
  rw [show ({0, 1} : Finset (Fin 2)) = req 0 from rfl, update_eq_self]

private theorem update_self_bid : update bid 0 6 = bid := by
  rw [show (6 : ℝ) = bid 0 from rfl, update_eq_self]

/-- The truthful utility of type `({a, b}, 6)` is `6 - 4 √2 > 0`. -/
theorem truthful_utility : losUtility (update req 0 {0, 1}) (update bid 0 6) order 0 {0, 1} 6 =
    6 - 4 * √2 := by
  rw [update_self_req, update_self_bid]
  have h : (0 : Fin 3) ∈ winners req bid order := by rw [winners_eq]; simp
  rw [losUtility, allocation_eq_of_mem _ _ _ h, MathlibExt.GameTheory.MechanismDesign.SingleMinded.value_of_subset (by decide)]
  simp only [losPayment, h, ↓reduceIte]
  rw [show req 0 = {0, 1} from rfl, losPrice_eq]

/-- Underbidding `5` gives utility `0 < 6 - 4 √2`. -/
example : losUtility (update req 0 {0, 1}) (update bid 0 5) order 0 {0, 1} 6 <
    losUtility (update req 0 {0, 1}) (update bid 0 6) order 0 {0, 1} 6 := by
  rw [truthful_utility, losUtility, allocation_eq_empty _ _ _ lose_at_five,
    losPayment_of_notMem lose_at_five, MathlibExt.GameTheory.MechanismDesign.SingleMinded.value_of_not_subset (by decide)]
  linarith [sqrt_two_lt]

/-- The general theorem covers every nonempty request and nonnegative bid. -/
example (S : Finset (Fin 2)) (hS : S.Nonempty) (b : ℝ) (hb : 0 ≤ b) :
    losUtility (update req 0 S) (update bid 0 b) order 0 {0, 1} 6 ≤
      losUtility (update req 0 {0, 1}) (update bid 0 6) order 0 {0, 1} 6 :=
  losUtility_le_truthful order_nodup (by decide) (by decide) hS (by norm_num) hb

/-- Reporting the subset `{a}` with bid `6`: it would win `{a}` but `{a}` alone has true gross
value zero, so the utility is minus the price. -/
example : losUtility (update req 0 {0}) (update bid 0 6) order 0 {0, 1} 6 ≤ 0 := by
  rw [losUtility]
  have hv : MathlibExt.GameTheory.MechanismDesign.SingleMinded.value ({0, 1} : Finset (Fin 2))
      (6 : ℝ)
      (allocation (update req 0 {0}) (update bid 0 6) order 0) = 0 := by
    by_cases h : (0 : Fin 3) ∈ winners (update req 0 {0}) (update bid 0 6) order
    · rw [allocation_eq_of_mem _ _ _ h, update_self, MathlibExt.GameTheory.MechanismDesign.SingleMinded.value_of_not_subset (by decide)]
    · rw [allocation_eq_empty _ _ _ h, MathlibExt.GameTheory.MechanismDesign.SingleMinded.value_of_not_subset (by decide)]
  rw [hv]
  linarith [losPayment_nonneg (req := update req 0 {0}) (bid := update bid 0 6) (order := order)
    (i := (0 : Fin 3))]

/-! ### A later accepted rival dictates the price, not the first raw overlap

Goods `0, 1`. Bidder `0` requests `{0}`. Rival `1` requests `{0, 1}` at bid `10` (score
`10 / √2 ≈ 7.07`), the highest-ranked request meeting `{0}`. Rival `2` requests `{1}` at `9`
and blocks rival `1` in the removal run. Rival `3` requests `{0}` at `3` and is accepted. -/

private def req' : Fin 4 → Finset (Fin 2) := ![{0}, {0, 1}, {1}, {0}]

private def bid' : Fin 4 → ℝ := ![1, 10, 9, 3]

private def order' : List (Fin 4) := [0, 1, 2, 3]

private theorem winners_erase' : winners req' bid' (order'.erase 0) = [2, 3] := by
  have h1 : (req' 1).card = 2 := by decide
  have h2 : (req' 2).card = 1 := by decide
  have h3 : (req' 3).card = 1 := by decide
  have n12 : ¬Outranks req' bid' 1 2 := by
    simp only [Outranks, rankKey, h1, h2]
    norm_num [bid']
  have o13 : Outranks req' bid' 1 3 := by
    simp only [Outranks, rankKey, h1, h3]
    norm_num [bid']
  have o23 : Outranks req' bid' 2 3 := by
    simp only [Outranks, rankKey, h2, h3]
    norm_num [bid']
  have hs : scanOrder req' bid' (order'.erase 0) = [2, 1, 3] := by
    simp [scanOrder, rankInsert, order', n12, o13, o23]
  rw [winners, hs]
  decide

/-- Only rival `3` blocks: rival `1` overlaps first in the ranking but loses the removal run. -/
theorem blockers_eq' : blockers req' bid' order' 0 {0} = [3] := by
  rw [blockers, winners_erase']
  decide

/-- The price is rival `3`'s score `3`, far below rival `1`'s `10 / √2`. -/
theorem losPrice_eq' : losPrice req' bid' order' 0 {0} = 3 := by
  have h3 : (req' 3).card = 1 := by decide
  rw [losPrice, price, blockers_eq']
  simp [blockerScore, score, h3, bid']

/-- The price uses scores from the removal run: rival `1` outscores the price but sets none. -/
example : losPrice req' bid' order' 0 {0} < score req' bid' 1 := by
  have h1 : (req' 1).card = 2 := by decide
  rw [losPrice_eq', score, h1]
  rw [lt_div_iff₀ (by positivity)]
  norm_num [bid']
  linarith [sqrt_two_lt]

end CSLibExtTest.GameTheory.SingleMindedPayment
