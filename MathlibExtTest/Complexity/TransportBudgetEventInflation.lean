/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TransportBudgetEventInflation
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example {I : Type*} [Fintype I] (p : I → ℝ) (nn : ∀ i, 0 ≤ p i) (one : (∑ i, p i) = 1)
    (A : Finset I) (non : A.Nonempty) :
    ∃ K : I → I → ℝ, (∀ i j, 0 ≤ K i j) ∧ (∀ i, (∑ j, K i j) = p i) ∧
      (∑ i, ∑ j ∈ A, K i j) = 1 := by
  obtain ⟨K, ok, _, _, _, _, _, sat, _⟩ := transport_budget_event_inflation p nn one
    (fun _ _ => 0) (fun _ _ => le_rfl) (fun _ => rfl) A non 0 le_rfl
  exact ⟨K, ok.1, ok.2.1, sat (by simp)⟩

example {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℝ) (nn : ∀ i, 0 ≤ p i)
    (c : I → I → ℝ) (nc : ∀ i j, 0 ≤ c i j) (diag : ∀ i, c i i = 0)
    (A : Finset I) (non : A.Nonempty) (s : ℝ) (pos : 0 < s)
    (gap : ∀ i, A.inf' non (c i) = 0 ∨ s ≤ A.inf' non (c i)) :
    (∑ i, p i * max (s - A.inf' non (c i)) 0) / s =
      ∑ i with A.inf' non (c i) ≤ 0, p i := by
  have th := (event_transport_prices_recover_distance_mass p nn c nc diag A non).2 0 s le_rfl pos
    (fun i => (gap i).imp Eq.le id)
  have n i : 0 ≤ A.inf' non (c i) := le_inf' _ _ (fun j _ => nc i j)
  simpa [max_eq_right (neg_nonpos.mpr (n _))] using th
