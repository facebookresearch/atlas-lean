/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.KellyAllocation
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.GameTheory.MechanismDesign.Kelly

open MathlibExt.GameTheory.MechanismDesign.Kelly
open MathlibExt.GameTheory.MechanismDesign.Kelly.Model
open scoped NNReal

private def linearModel : Model (Fin 2) where
  capacity := 12
  capacity_pos := by norm_num
  utility := fun _ x ↦ x
  admissible := fun _ ↦
    ⟨concaveOn_id (convex_Ici 0), strictMono_id.strictMonoOn _, differentiableOn_id⟩

private def unequalBids (i : Fin 2) : ℝ≥0 := if i = 0 then 2 else 6

private theorem unequalTotal : totalBid unequalBids = 8 := by
  norm_num [totalBid, unequalBids, Fin.sum_univ_two]

-- Two distinct shares distinguish proportional allocation from an equal split.
example : linearModel.price unequalBids = 2 / 3 ∧
    linearModel.allocation unequalBids 0 = 3 ∧ linearModel.allocation unequalBids 1 = 9 := by
  norm_num [price, allocation, linearModel, unequalBids, unequalTotal]

example : linearModel.payoff unequalBids 0 = 1 ∧ linearModel.payoff unequalBids 1 = 3 := by
  norm_num [payoff, allocation, linearModel, unequalBids, unequalTotal]

-- A zero total must not allocate any of the available capacity.
example (i : Fin 2) : linearModel.allocation (fun _ ↦ 0) i = 0 := by
  simp [allocation, totalBid]

private def clearingBids (i : Fin 2) : ℝ≥0 := if i = 0 then 2 else 10

private theorem clearingTotal : totalBid clearingBids = 12 := by
  norm_num [totalBid, clearingBids, Fin.sum_univ_two]

private theorem clearingPrice : linearModel.price clearingBids = 1 := by
  norm_num [price, linearModel, clearingTotal]

-- At the fixed clearing price, the linear user's utility minus its bid is zero for every bid.
private theorem competitive : linearModel.IsPriceTakingEquilibrium clearingBids := by
  constructor
  · rw [clearingPrice]
    norm_num
  · intro i w
    change (w : ℝ) / linearModel.price clearingBids - (w : ℝ) ≤
      linearModel.allocation clearingBids i - (clearingBids i : ℝ)
    rw [allocation_eq_bid_div_price, clearingPrice]
    simp

example : linearModel.IsSocialOptimum (linearModel.allocation clearingBids) :=
  linearModel.isSocialOptimum_of_isPriceTakingEquilibrium _ competitive

-- The same bid profile is not a Nash equilibrium: user 0 can bid 1, get 12/11, and pay 1.
private theorem reducedTotal : totalBid (Function.update clearingBids 0 1) = 11 := by
  norm_num [totalBid, Fin.sum_univ_two, clearingBids]

private theorem profitable : linearModel.payoff clearingBids 0 <
    linearModel.payoff (Function.update clearingBids 0 1) 0 := by
  norm_num [payoff, allocation, linearModel, clearingTotal, reducedTotal, clearingBids]

example : ¬ linearModel.IsPriceAnticipatingEquilibrium clearingBids := by
  intro h
  exact (not_le_of_gt profitable) ((linearModel.isPriceAnticipatingEquilibrium_iff _).mp h 0 1)

end MathlibExtTest.GameTheory.MechanismDesign.Kelly
