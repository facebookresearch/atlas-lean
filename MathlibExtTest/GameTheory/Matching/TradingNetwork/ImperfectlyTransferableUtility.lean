/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.TradingNetwork.ImperfectlyTransferableUtility
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for trading networks with imperfectly transferable utility

Competitive equilibrium outcomes are trail-stable in any network, and a locally blocking trail
locally improves on the outcome. In the quasilinear network of one trade from a seller with cost
`1` to a buyer with value `2`, the seller receives the price and the buyer pays it, and trading at
`3/2` is a competitive equilibrium, so its outcome is trail-stable.
-/

namespace MathlibExtTest.GameTheory.Matching.TradingNetwork.ImperfectlyTransferable

open MathlibExt.GameTheory.Matching.TradingNetwork ITUTradingNetwork Finset

example {F Ω : Type*} [DecidableEq F] [DecidableEq Ω] [Fintype Ω] (N : ITUTradingNetwork F Ω)
    {Ξ : Finset Ω} {p : Ω → ℝ} (h : N.IsCompetitiveEquilibrium Ξ p) :
    N.IsTrailStable (outcomeOf Ξ p) :=
  IsCompetitiveEquilibriumOutcome.isTrailStable ⟨Ξ, p, h, rfl⟩

example {F Ω : Type*} [DecidableEq F] [DecidableEq Ω] (N : ITUTradingNetwork F Ω)
    {A : Finset (Ω × ℝ)} {l : List (Ω × ℝ)} (h : N.LocallyBlocks A l) : N.LocallyImproves A l :=
  h.locallyImproves

/-- The valuation of the one trade: `-1` for its seller `0`, `2` for its buyer `1`. -/
noncomputable def oneTradeValue (f : Fin 2) (Ξ : Finset (Fin 1)) : EReal :=
  if Ξ = ∅ then ((0 : ℝ) : EReal) else if f = 0 then ((-1 : ℝ) : EReal) else ((2 : ℝ) : EReal)

/-- Firm `0` sells the one trade to firm `1`, with quasilinear utilities. -/
noncomputable def oneTrade : ITUTradingNetwork (Fin 2) (Fin 1) :=
  ofValuation (fun _ => 0) (fun _ => 1) (fun _ => by decide) oneTradeValue
    (fun f Ξ => by
      rw [filter_true_of_mem fun ω _ => by fin_cases f <;> simp])
    (fun f Ξ => by unfold oneTradeValue; split_ifs <;> exact EReal.coe_ne_top _)
    (fun f => by simp only [oneTradeValue, ↓reduceIte]; exact EReal.coe_ne_bot _)

example : oneTrade.transferAt 0 0 (3 / 2) = 3 / 2 := by
  simp [transferAt, oneTrade, ofValuation]

example : oneTrade.transferAt 1 0 (3 / 2) = -(3 / 2) := by
  simp [transferAt, oneTrade, ofValuation]

/-- The sets of trades are `∅` and `{0}`. -/
theorem finset_fin_one (Ψ : Finset (Fin 1)) : Ψ = ∅ ∨ Ψ = {0} := by
  rcases Ψ.eq_empty_or_nonempty with h | ⟨ω, hω⟩
  · exact Or.inl h
  · refine Or.inr (eq_singleton_iff_unique_mem.2 ⟨Subsingleton.elim ω 0 ▸ hω, fun x _ => ?_⟩)
    exact Subsingleton.elim x 0

theorem oneTrade_isCompetitiveEquilibrium :
    oneTrade.IsCompetitiveEquilibrium {0} fun _ => 3 / 2 := by
  intro f
  have hinv : ∀ ω, oneTrade.Involves f ω := fun ω => by
    fin_cases f
    · exact Or.inl rfl
    · exact Or.inr rfl
  rw [filter_true_of_mem fun ω _ => hinv ω]
  refine ⟨fun ω _ => mem_filter.2 ⟨mem_univ _, hinv ω⟩, fun Φ _ => ?_⟩
  rcases finset_fin_one Φ with rfl | rfl
  · fin_cases f
    · simp [oneTrade, ofValuation, oneTradeValue, priceTransfers, transferAt]
      rw [show (-1 : EReal) = ((-1 : ℝ) : EReal) by simp, ← EReal.coe_add]
      exact EReal.coe_nonneg.2 (by norm_num)
    · simp [oneTrade, ofValuation, oneTradeValue, priceTransfers, transferAt]
      rw [show -(((3 / 2 : ℝ)) : EReal) = ((-(3 / 2) : ℝ) : EReal) by simp, ← EReal.coe_add]
      exact EReal.coe_nonneg.2 (by norm_num)
  · exact le_rfl

example : oneTrade.IsTrailStable {((0 : Fin 1), (3 / 2 : ℝ))} := by
  simpa [outcomeOf] using IsCompetitiveEquilibriumOutcome.isTrailStable
    ⟨_, _, oneTrade_isCompetitiveEquilibrium, rfl⟩

end MathlibExtTest.GameTheory.Matching.TradingNetwork.ImperfectlyTransferable
