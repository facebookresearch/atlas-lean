/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Externalities.IrreversibleEmissionReduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A model with `r = 1`, `α = 0`, `σ₁ = 1`, no decay, `β = 1`, `σ₂ = 0`, `E₀ = 1` and `k = 1`,
whose characteristic equation is `1 = γ (γ - 1) / 2 + η`: it holds at `(γ, η) = (2, 0)` and fails
at `(3, 0)`. The zero function does not solve the Bellman equation of the adopt region, and no
function paired with itself solves the Bellman system, since value matching charges the sunk
cost. -/

open Domains.Economics.IrreversibleEmissionReduction

namespace IrreversibleEmissionReductionTest

/-- A model with no decay. -/
private def ex : Model where
  r := 1
  α := 0
  σ₁ := 1
  δ := 0
  β := 1
  σ₂ := 0
  E₀ := 1
  k := 1
  α_lt_r := by norm_num
  σ₁_nonneg := by norm_num
  δ_nonneg := le_rfl
  σ₂_nonneg := le_rfl
  k_pos := by norm_num

example : socialBenefit 2 3 = -18 := by norm_num [socialBenefit]

-- The adopt region's explicit solution.
example : ex.SolvesAdoptBellman
    (fun θ M => -(θ * M ^ 2) / (ex.r - ex.α) - ex.σ₂ ^ 2 * θ / (ex.r - ex.α) ^ 2) :=
  (ex.bellmanSolutions_noDecay rfl).1

-- The no-adopt region's explicit solution with `a = 1`, `γ = 2` and `η = 0`, which solve the
-- characteristic equation.
example : ex.SolvesNoAdoptBellman (fun θ M => 1 * θ ^ (2 : ℝ) * Real.exp (0 * M) -
    θ * M ^ 2 / (ex.r - ex.α) - 2 * ex.β ^ 2 * ex.E₀ ^ 2 * θ / (ex.r - ex.α) ^ 3 -
    2 * ex.β * ex.E₀ * θ * M / (ex.r - ex.α) ^ 2 - ex.σ₂ ^ 2 * θ / (ex.r - ex.α) ^ 2) :=
  ((ex.bellmanSolutions_noDecay rfl).2 1 2 0).2 (Or.inr (by norm_num [ex]))

-- With `γ = 3` the characteristic equation fails, and the function with `a = 1` is no solution.
example : ¬ ex.SolvesNoAdoptBellman (fun θ M => 1 * θ ^ (3 : ℝ) * Real.exp (0 * M) -
    θ * M ^ 2 / (ex.r - ex.α) - 2 * ex.β ^ 2 * ex.E₀ ^ 2 * θ / (ex.r - ex.α) ^ 3 -
    2 * ex.β * ex.E₀ * θ * M / (ex.r - ex.α) ^ 2 - ex.σ₂ ^ 2 * θ / (ex.r - ex.α) ^ 2) := by
  intro h
  have := ((ex.bellmanSolutions_noDecay rfl).2 1 3 0).1 h
  norm_num [ex] at this

-- The zero function does not solve the Bellman equation of the adopt region.
example : ¬ ex.SolvesAdoptBellman fun _ _ => 0 := by
  rintro ⟨-, h⟩
  have := h 1 one_pos 1
  norm_num [socialBenefit] at this

-- No function paired with itself solves the Bellman system: value matching charges the sunk cost.
example (W : ℝ → ℝ → ℝ) (θstar : ℝ → ℝ) : ¬ ex.IsBellmanSolution W W θstar := by
  rintro ⟨-, -, -, -, h⟩
  have hK : ex.k * ex.E₀ = 1 := by norm_num [ex]
  linarith [(h 0).2.1]

end IrreversibleEmissionReductionTest
