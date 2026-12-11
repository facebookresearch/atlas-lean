/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.SIRThreePhaseOptimalTesting
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Checks for the SIR testing vector field, feasibility, and infinite-horizon cost -/

open Convexity Domains.Biology.Epidemiology.SIRTesting MeasureTheory Set

-- At the cap, testing balances undetected infections, not all infections.
example : vectorField 4 1 (1 / 2) 2 ![1 / 2, 1 / 4, 1 / 8, 1 / 8] =
    ![-(1 / 2), 0, 1 / 8, 3 / 8] := by
  funext k
  fin_cases k <;> norm_num [vectorField]

-- Once βs = γ, the balancing rate is zero. Below the cap it need not be applied.
example {β γ η θ : ℝ} {x : Fin 4 → ℝ} (hu : x 1 ≠ 0) (hη : η ≠ 0) (hh : β * x 0 = γ) :
    vectorField β γ η θ x 1 = 0 ↔ θ = 0 := by
  rw [undetected_rate_zero_iff hu hη, hh, sub_self, zero_div]

-- A disease-free population remains stationary without testing, regardless of transmission.
example (β : ℝ → ℝ) (γ η cap : ℝ) (hc : 0 ≤ cap) (x₀ : StdSimplex ℝ (Fin 4))
    (hu : x₀.weights 1 = 0) (hd : x₀.weights 2 = 0) :
    IsFeasible β γ η cap x₀ (fun _ => 0) (fun _ => x₀) := by
  have hv (t : ℝ) (k : Fin 4) : vectorField (β t) γ η 0 x₀.weights k = 0 := by
    fin_cases k <;> simp [vectorField, hu, hd]
  refine ⟨fun _ _ => le_rfl, fun _ _ => intervalIntegrable_const, ?_, ?_⟩
  · intro t ht
    simpa only [hu] using hc
  · intro t ht k
    simp only [hv]
    exact ⟨intervalIntegrable_const, by simp⟩

example : testingCost (fun _ => 0) = 0 := by simp [testingCost]

-- Divergent costs are not silently assigned the real-valued integral's default zero.
example : testingCost (fun _ => 1) = ⊤ := by simp [testingCost]
