/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.SupplyChainEconomy

/-!
# Tests for the supply-chain economy

On the one-link network in which firm `0` buys from firm `1`: the link is a production network;
summing gross profits cancels every intermediate sale and transfer, leaving the final good
producer's output minus all labour; and, when the contracted price makes the input unprofitable,
the labour-only allocation is an outcome for every pair of fixed costs that the labour supply
covers, positive ones included.
-/

open Domains.Economics.SupplyChain

namespace DomainsTest.Economics.SupplyChainEconomy

/-- The one-link network in which firm `0` buys from firm `1`. -/
abbrev oneLink : Finset (Fin (1 + 1) × Fin (1 + 1)) := {(0, 1)}

/-- The single link from supplier `1` to customer `0` is a production network. -/
example : IsNetwork oneLink := by
  intro e he
  simp only [oneLink, Finset.mem_singleton] at he
  subst he
  decide

/-- Summing gross profits over all firms cancels the intermediate sales and the transfers on the
link, leaving the final good producer's output minus all labour. -/
example (κ : Contracts 1) (α : Allocation 1) :
    ∑ i, grossProfit oneLink κ α i = α.y 0 - ∑ i, α.lab i := by
  simp +decide [grossProfit, Fin.sum_univ_succ, Finset.filter_singleton]
  ring

/-- If the contracted price makes the input from firm `1` unprofitable for firm `0` (`hF`), the
allocation in which firm `0` produces `L` units with labour alone, firm `1` is idle and the
household consumes `L - (c 0 1 + s 0 1)` is an outcome of the one-link network, whenever the fixed
costs on the link do not exceed `L` (`hc`), so that consumption is nonnegative. -/
example {d : ℕ} (E : SupplyChainEconomy 1 d) (κ : Contracts 1) (hL : 0 ≤ E.L)
    (hc : E.c 0 1 + E.s 0 1 ≤ E.L)
    (hF : ∀ (I : Finset (Fin (1 + 1))) (L' : ℝ) (X' : Fin (1 + 1) → ℝ),
      (∀ j ∈ I, ((0 : Fin (1 + 1)), j) ∈ oneLink) → 0 ≤ L' → (∀ j, 0 ≤ X' j) →
        E.F 0 I (E.A 0 I) L' (fun j : I => X' j.1) ≤ L' + (κ (0, 1)).1 * X' 1) :
    IsOutcome E oneLink κ
      ⟨fun _ => 0, fun i => if i = 0 then E.L else 0, fun i => if i = 0 then E.L else 0,
        E.L - (E.c 0 1 + E.s 0 1)⟩ := by
  have two : ∀ j : Fin (1 + 1), j = 0 ∨ j = 1 := by decide
  unfold IsOutcome
  refine ⟨fun i => ?_, ?_, ?_⟩
  · unfold CostMinimizing
    rcases two i with rfl | rfl
    · refine ⟨∅, by simp, by simp [hL], by simp, by simp, ?_, ?_⟩
      · show E.L ≤ E.F 0 ∅ (E.A 0 ∅) E.L (fun _ => 0)
        exact (E.finalLaborAlone E.L hL).symm.le
      · intro I' L' X' hI' hL' hX' _ hy
        have h := hF I' L' X' hI' hL' hX'
        change E.L ≤ _ at hy
        simp +decide [Finset.filter_singleton]
        linarith
    · refine ⟨∅, by simp, by simp, by simp, by simp, ?_, ?_⟩
      · show (0 : ℝ) ≤ E.F 1 ∅ (E.A 1 ∅) 0 (fun _ => 0)
        simp [E.laborEssential]
      · intro I' L' X' _ hL' _ _ _
        simp +decide [Finset.filter_singleton, hL']
  · unfold HouseholdOptimal
    refine ⟨by dsimp only; linarith, ?_⟩
    simp +decide [netProfit, grossProfit, Fin.sum_univ_succ, Finset.filter_singleton]
    ring
  · unfold MarketsClear
    refine ⟨fun j hj => ?_, ?_, ?_⟩
    · rcases two j with rfl | rfl
      · exact absurd rfl hj
      · simp +decide [Finset.filter_singleton]
    · simp [oneLink]
    · simp

end DomainsTest.Economics.SupplyChainEconomy
