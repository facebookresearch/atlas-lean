/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Ecology.StochasticFoodChain

/-! Tests for the stochastic food chain without predator self-limitation: the one-species
equilibrium and the second invasion rate, monotonicity of invasion rates down the chain, and the
solution functional at time zero. -/

open WantedExt.Biology.StochasticFoodChainWanted Domains.Biology.Ecology.StochasticFoodChain

/-- The one-species equilibrium is `preyGrowth / selfLimitation`. -/
example (a : Coefficients 2) (ha : a.Positive) (Γ : Matrix (Fin 2) (Fin 2) ℝ) :
    equilibrium a Γ 1 0 = preyGrowth a Γ / a.selfLimitation :=
  FoodChainTwo.equilibrium_one_zero ha

/-- `I₂ = -predatorDeath 1 + efficiency 1 * preyGrowth / selfLimitation`. -/
example (a : Coefficients 2) (ha : a.Positive) (Γ : Matrix (Fin 2) (Fin 2) ℝ) :
    invasion a Γ 2 = -predatorDeath a Γ 1 + a.efficiency 1 * (preyGrowth a Γ / a.selfLimitation) :=
  FoodChainTwo.invasion_two ha

/-- A positive invasion rate of the third species forces positive invasion rates of the first
two. -/
example (a : Coefficients 3) (ha : a.Positive) (Γ : Matrix (Fin 3) (Fin 3) ℝ)
    (h : 0 < invasion a Γ 3) : 0 < invasion a Γ 1 ∧ 0 < invasion a Γ 2 :=
  ⟨FoodChainEq.invasion_pos_of_le ha Γ le_rfl h 1 le_rfl (by norm_num),
    FoodChainEq.invasion_pos_of_le ha Γ le_rfl h 2 (by norm_num) (by norm_num)⟩

/-- The solution functional starts at the initial state. -/
example {n : ℕ} (a : Coefficients n) (ha : a.Positive) (Γ : Matrix (Fin n) (Fin n) ℝ)
    {w : NNReal → Fin n → ℝ} (hw : Continuous w) (hw0 : w 0 = 0) {x : State n}
    (hx : x ∈ closedOrthant n) : FoodChainFlow.flow a Γ x w 0 = x :=
  (FoodChainFlow.isSolution_flow ha hw hw0 hx).2.1
