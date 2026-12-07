/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Finance.StrategicValueOfInformation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tests for strategic value of information in the two-state offer game -/

open MathlibExt.Economics.Finance.ValueOfInformation
open Set

local notation "I" => Icc (0 : ℝ) 1

-- A one-quarter offer rate puts probability one eighth on each state-and-offer outcome.
example : ((1 / 8 : ℝ) / (1 / 8 + 1 / 8)) = 1 / 2 := by norm_num

-- With no information the buyer averages gains −1/2 and 3/2. With information only
-- the low type trades on an offer, so the gain is half of −1/2.
example : buyerOfferGain 1 1 = 1 / 2 ∧ buyerOfferGain 1 0 = -(1 / 4) := by
  norm_num [buyerOfferGain_eq]

-- Choosing the best continuation when uninformed and choosing to offer are both optimal.
example : IsMaxOn (fun x => sellerTradeWealth (1 / 2) x x) I 1 ∧
    IsMaxOn (fun x => x * buyerOfferGain 1 1) I 1 := by
  rw [show buyerOfferGain 1 1 = (1 / 2 : ℝ) by norm_num [buyerOfferGain_eq]]
  simp only [isMaxOn_iff, sellerTradeWealth_eq]
  exact ⟨fun x hx => by linarith [hx.2], fun x hx => by linarith [hx.2]⟩

-- Even with no offer, the low type would sell for 3/2 rather than keep an asset worth zero.
-- The high type prefers to keep an asset worth 2, and the buyer prefers not to offer.
example : IsMaxOn (fun x => sellerTradeWealth 0 x 0) I 1 ∧
    IsMaxOn (fun x => sellerTradeWealth 1 0 x) I 0 ∧
    IsMaxOn (fun x => x * buyerOfferGain 1 0) I 0 := by
  rw [show buyerOfferGain 1 0 = -(1 / 4 : ℝ) by norm_num [buyerOfferGain_eq]]
  simp only [isMaxOn_iff, sellerTradeWealth_eq]
  exact ⟨fun x hx => by linarith [hx.2], fun x hx => by linarith [hx.1],
    fun x hx => by linarith [hx.1]⟩

-- Mixing in acceptance at the high type is suboptimal conditional on an offer, even off path.
example : ¬ IsMaxOn (fun x => sellerTradeWealth 1 0 x) I (1 / 2) := by
  intro h
  have hdev := isMaxOn_iff.mp h 0 (left_mem_Icc.mpr zero_le_one)
  norm_num [sellerTradeWealth_eq] at hdev

-- An interior buyer mixture is likewise not optimal when the low type alone accepts.
example : ¬ IsMaxOn (fun x => x * buyerOfferGain 1 0) I (1 / 2) := by
  intro h
  have hdev := isMaxOn_iff.mp h 0 (left_mem_Icc.mpr zero_le_one)
  norm_num [buyerOfferGain_eq] at hdev

-- With trade in both states the seller receives the price; without trade she keeps 0 or 2.
example : sellerTradeWealth (1 / 2) 1 1 = 3 / 2 ∧ sellerTradeWealth (1 / 2) 0 0 = 1 ∧
    sellerTradeWealth (1 / 2) 0 0 < sellerTradeWealth (1 / 2) 1 1 := by
  norm_num [sellerTradeWealth_eq]

-- A client rules out an offer in any informed equilibrium, without comparing payoffs itself.
example {q a₀ a₂ : ℝ} (hq : q ∈ I) (h₀ : a₀ ∈ I) (h₂ : a₂ ∈ I)
    (hb : IsMaxOn (fun x => x * buyerOfferGain a₀ a₂) I q)
    (hl : IsMaxOn (fun x => sellerTradeWealth 0 x 0) I a₀)
    (hh : IsMaxOn (fun x => sellerTradeWealth 1 0 x) I a₂) : q = 0 :=
  ((seller_information_can_harm.2.2.1 q hq a₀ h₀ a₂ h₂).mp ⟨hb, hl, hh⟩).1
