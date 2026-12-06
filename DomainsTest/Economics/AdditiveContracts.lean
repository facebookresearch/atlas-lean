/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.AdditiveContracts
public import Mathlib.Basic.Real.Basic

/-!
# Exercises on additive combinatorial contracts

Compute a two-action optimizer, distinguish favorable selection from uniqueness, and exhibit a
share at which the singleton threshold rule fails for a complementary technology.
-/

@[expose] public section

namespace DomainsTest.Economics.AdditiveContracts

open Domains.Economics.AdditiveContracts

/-- Two actions with different singleton thresholds: `1/4` and `3/4`. -/
def twoItems : Model 2 ℚ where
  weight i := if i = 0 then 1 / 2 else 1 / 4
  itemCost i := if i = 0 then 1 / 8 else 3 / 16
  weight_nonneg := by decide +kernel
  weight_sum_le_one := by decide +kernel
  itemCost_pos := by decide +kernel

/-- Compute the complete candidate list, the optimizer, its bundle, and its profit. -/
theorem exercise_twoItems_search :
    twoItems.candidates = [0, 1 / 4, 3 / 4] ∧
      twoItems.optimalShare = 1 / 4 ∧
      twoItems.thresholdReply twoItems.optimalShare = {0} ∧
      twoItems.shareProfit twoItems.optimalShare = 3 / 8 ∧
      twoItems.profitItemEvaluations = 6 := by
  decide +kernel

/-- At the first threshold both acting and doing nothing are best responses, but acting strictly
favors the principal. -/
theorem exercise_twoItems_tie :
    twoItems.BestResponse (1 / 4) {0} ∧ twoItems.BestResponse (1 / 4) ∅ ∧
      twoItems.profit (1 / 4) ∅ < twoItems.profit (1 / 4) {0} := by
  have hset : twoItems.thresholdReply (1 / 4) = {0} := by decide +kernel
  have herase : (twoItems.thresholdReply (1 / 4)).erase 0 = ∅ := by decide +kernel
  have heq : twoItems.itemCost 0 = (1 / 4) * twoItems.weight 0 := by decide +kernel
  refine ⟨?_, ?_, by decide +kernel⟩
  · simpa only [hset] using twoItems.thresholdReply_bestResponse (1 / 4)
  · simpa only [herase] using (twoItems.thresholdReply_erase_bestResponse heq).1

/-- No real linear share in `[0,1]`, rational or not, improves on the computed `3/8`. -/
theorem exercise_twoItems_real_optimum (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (S : Finset (Fin 2)) (hS : (twoItems.ratCast ℝ).BestResponse a S) :
    (twoItems.ratCast ℝ).profit a S ≤ 3 / 8 := by
  have h := twoItems.ratCast_optimalShare_maximizes ℝ ha0 ha1 hS
  rw [twoItems.profit_ratCast, ← twoItems.shareProfit_eq, exercise_twoItems_search.2.2.2.1] at h
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

/-- The same upper bound holds when shares are wages on the actual binary outcome. -/
theorem exercise_twoItems_binary_optimum (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (S : Finset (Fin 2))
    (hS : (twoItems.ratCast ℝ).toHiddenAction.BestResponse (fun o => if o = 1 then a else 0) S) :
    (twoItems.ratCast ℝ).toHiddenAction.profit (fun o => if o = 1 then a else 0) S ≤ 3 / 8 := by
  have h := twoItems.ratCast_optimalShare_hiddenAction.2.2 a ha0 ha1 S hS
  rw [(twoItems.ratCast ℝ).toHiddenAction_profit_share (twoItems.optimalShare : ℝ),
    twoItems.profit_ratCast, ← twoItems.shareProfit_eq, exercise_twoItems_search.2.2.2.1] at h
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

/-- All singleton thresholds are out of range: one action has zero weight and the other
costs more than its singleton weight. -/
def outOfRange : Model 2 ℚ where
  weight i := if i = 0 then 0 else 1 / 2
  itemCost i := if i = 0 then 1 / 4 else 1
  weight_nonneg := by decide +kernel
  weight_sum_le_one := by decide +kernel
  itemCost_pos := by decide +kernel

/-- If no threshold is reachable, zero is the sole candidate, and even share one selects no
costly actions. -/
theorem exercise_all_out_of_range :
    outOfRange.candidates = [0] ∧ outOfRange.optimalShare = 0 ∧
      outOfRange.thresholdReply 1 = ∅ ∧ outOfRange.shareProfit outOfRange.optimalShare = 0 := by
  decide +kernel

-- Above the allowed interval [0,1], the candidate list need not represent the threshold bundle.
-- In the same example the second item breaks even at share 2, which is not a candidate.
example : outOfRange.candidates = [0] ∧ outOfRange.thresholdReply 0 = ∅ ∧
    outOfRange.thresholdReply 2 = {1} ∧
    ¬ ∃ b ∈ outOfRange.candidates, outOfRange.thresholdReply b = outOfRange.thresholdReply 2 := by
  refine ⟨exercise_all_out_of_range.1, by decide +kernel, by decide +kernel, ?_⟩
  rintro ⟨b, hb, heq⟩
  rw [exercise_all_out_of_range.1, List.mem_singleton] at hb
  subst b
  exact (by decide +kernel : outOfRange.thresholdReply 0 ≠ outOfRange.thresholdReply 2) heq

/-- Two actions enter together at `1/2`, and the third enters at the endpoint `1`. -/
def equalAndEndpoint : Model 3 ℚ where
  weight _ := 1 / 4
  itemCost i := if i = 2 then 1 / 4 else 1 / 8
  weight_nonneg := by decide +kernel
  weight_sum_le_one := by decide +kernel
  itemCost_pos := by decide +kernel

/-- Repeated thresholds do not cause an error or break the candidate bound; the endpoint is
retained and its score vanishes. -/
theorem exercise_repeated_and_endpoint :
    equalAndEndpoint.candidates = [0, 1 / 2, 1 / 2, 1] ∧
      equalAndEndpoint.optimalShare = 1 / 2 ∧
      equalAndEndpoint.thresholdReply (1 / 2) = {0, 1} ∧
      equalAndEndpoint.thresholdReply 1 = Finset.univ ∧ equalAndEndpoint.shareProfit 1 = 0 ∧
      equalAndEndpoint.profitItemEvaluations = 12 := by
  decide +kernel

/-- With no actions, the empty bundle is the only possibility. -/
def noItems : Model 0 ℚ where
  weight := Fin.elim0
  itemCost := Fin.elim0
  weight_nonneg i := nomatch i
  weight_sum_le_one := by decide +kernel
  itemCost_pos i := nomatch i

/-- The zero-action search still returns a feasible share and uses no item evaluations. -/
theorem exercise_no_items :
    noItems.candidates = [0] ∧ noItems.optimalShare = 0 ∧ noItems.profitItemEvaluations = 0 := by
  decide +kernel

/-- Two distinct commissions tie for the highest profit, unlike the two-item example above. -/
def equalProfitItems : Model 2 ℚ where
  weight i := if i = 0 then 1 / 2 else 1 / 4
  itemCost _ := 1 / 8
  weight_nonneg := by decide +kernel
  weight_sum_le_one := by decide +kernel
  itemCost_pos := by decide +kernel

/-- Distinct candidate shares can earn the same maximum profit. The search returns the first
such share in its candidate-list order. -/
theorem exercise_equal_profit_first_candidate :
    equalProfitItems.candidates = [0, 1 / 4, 1 / 2] ∧
      equalProfitItems.shareProfit 0 = 0 ∧
      equalProfitItems.shareProfit (1 / 4) = 3 / 8 ∧
      equalProfitItems.shareProfit (1 / 2) = 3 / 8 ∧
      equalProfitItems.optimalShare = 1 / 4 := by
  decide +kernel

/-- The singleton observations for a technology whose value requires both actions. -/
def zeroSingletonView : Model 2 ℚ where
  weight _ := 0
  itemCost _ := 1 / 4
  weight_nonneg := by decide +kernel
  weight_sum_le_one := by decide +kernel
  itemCost_pos := by decide +kernel

/-- The true success probability is one only after taking both actions. -/
def complementarySuccess (S : Finset (Fin 2)) : ℚ := if S = Finset.univ then 1 else 0

/-- The true utility uses the complementary payoff but the same additive costs. -/
def complementaryUtility (a : ℚ) (S : Finset (Fin 2)) : ℚ :=
  a * complementarySuccess S - zeroSingletonView.cost S

/-- All singleton inputs are correct, yet the singleton rule selects the empty bundle while
the true complementary technology gives strictly higher utility to taking both actions. -/
theorem exercise_complementarity_refutes_threshold :
    (∀ i : Fin 2, complementarySuccess {i} = zeroSingletonView.weight i) ∧
      complementarySuccess Finset.univ = 1 ∧
      zeroSingletonView.thresholdReply (3 / 4) = ∅ ∧
      complementaryUtility (3 / 4) (zeroSingletonView.thresholdReply (3 / 4)) = 0 ∧
      complementaryUtility (3 / 4) Finset.univ = 1 / 4 ∧
      complementaryUtility (3 / 4) (zeroSingletonView.thresholdReply (3 / 4)) <
        complementaryUtility (3 / 4) Finset.univ := by
  decide +kernel

end DomainsTest.Economics.AdditiveContracts
