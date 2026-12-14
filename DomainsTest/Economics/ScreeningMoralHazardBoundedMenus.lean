/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.ScreeningMoralHazardBoundedMenus
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Tests for `Domains.Economics.ScreeningMoralHazardBoundedMenus`

* With finitely many types, the single-contract mechanism gives the principal at least the total
  payoff of the bounded mechanism it dominates.
* A bounded mechanism that already offers a single contract `w` is dominated by a mechanism that
  offers a single contract, whose efforts are optimal for every type.
-/

open Domains.Economics.ScreeningMoralHazard Domains.Economics.ScreeningMoralHazardBoundedMenus

variable {Θ E : Type*} {N : ℕ} [TopologicalSpace E] [CompactSpace E]

example [Fintype Θ] (M : Model Θ E N) {h : Fin N → ℝ} {I : E → Θ → ℝ}
    (hMS : ∀ e e' θ i, M.prob θ e i - M.prob θ e' i = (I e' θ - I e θ) * h i)
    (m : Mechanism M) (hb : m.IsBounded) :
    ∃ (m' : Mechanism M) (w : Fin N → ℝ), m'.OffersSingleContract w ∧
      ∑ θ, M.principalPayoff θ (m.effort θ) (m.contract θ) ≤
        ∑ θ, M.principalPayoff θ (m'.effort θ) (m'.contract θ) := by
  obtain ⟨m', w, hw, hdom⟩ := single_contract_dominates_bounded_menu M hMS m hb
  refine ⟨m', w, hw, Finset.sum_le_sum fun θ _ => ?_⟩
  rw [hw θ]
  exact (hdom θ).2

example (M : Model Θ E N) {h : Fin N → ℝ} {I : E → Θ → ℝ}
    (hMS : ∀ e e' θ i, M.prob θ e i - M.prob θ e' i = (I e' θ - I e θ) * h i)
    (m : Mechanism M) (hb : m.IsBounded) (θ : Θ) (e' : E) :
    ∃ (m' : Mechanism M) (w : Fin N → ℝ), m'.OffersSingleContract w ∧
      M.agentPayoff θ e' w ≤ M.agentPayoff θ (m'.effort θ) w ∧ ∀ i, 0 ≤ w i := by
  obtain ⟨m', w, hw, hdom⟩ := single_contract_dominates_bounded_menu M hMS m hb
  refine ⟨m', w, hw, (hdom θ).1 e', fun i => ?_⟩
  have := m'.limitedLiability θ i
  rwa [hw θ] at this
