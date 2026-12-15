/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Ecology.StochasticFoodChain.Model
public import Domains.Biology.Ecology.StochasticFoodChain.Equilibrium
import all Domains.Biology.Ecology.StochasticFoodChain.BrownianGrowth
public import Domains.Biology.Ecology.StochasticFoodChain.TwoSpeciesRates
public import Mathlib

/-! Helpers for the stochastic food chain persistence and extinction theorem. -/

@[expose] public section

open Domains.Biology.Ecology.StochasticFoodChain
open MeasureTheory ProbabilityTheory Filter WantedExt.Biology.StochasticFoodChainWanted
open scoped NNReal Topology

namespace Domains.Biology.Ecology.StochasticFoodChain.FoodChainTwo
variable {a : Coefficients 2} {Γ : Matrix (Fin 2) (Fin 2) ℝ}

theorem logDrift_zero (y : State 2) :
    logDrift a Γ y 0 = preyGrowth a Γ - a.selfLimitation * y 0 - a.attack 0 * y 1 := by
  simp [logDrift, correctedGrowth, coordinate]
  ring

theorem logDrift_one (y : State 2) :
    logDrift a Γ y 1 = -predatorDeath a Γ 1 + a.efficiency 1 * y 0 := by
  simp [logDrift, correctedGrowth, coordinate]

theorem equilibrium_one_zero (ha : a.Positive) :
    equilibrium a Γ 1 0 = preyGrowth a Γ / a.selfLimitation := by
  have h0 := FoodChainEq.row_equilibrium ha Γ (j := 1) le_rfl (by norm_num) (i := 0) (by norm_num)
  simp only [FoodChainEq.row, ↓reduceIte, zero_add,
    FoodChainEq.equilibrium_of_le Γ (show 1 ≤ 1 from le_rfl), mul_zero, add_zero,
    correctedGrowth] at h0
  have hs := FoodChainEq.selfLimitation_pos ha
  field_simp
  linarith

theorem invasion_two (ha : a.Positive) :
    invasion a Γ 2 = -predatorDeath a Γ 1 +
      a.efficiency 1 * (preyGrowth a Γ / a.selfLimitation) := by
  rw [show invasion a Γ 2 = -predatorDeath a Γ (2 - 1) +
      coordinate a.efficiency (2 - 1) * equilibrium a Γ (2 - 1) (2 - 2) by simp [invasion]]
  simp only [show (2 : ℕ) - 1 = 1 from rfl, show (2 : ℕ) - 2 = 0 from rfl,
    equilibrium_one_zero ha]
  rw [FoodChainEq.coordinate_of_lt _ (show 1 < 2 by norm_num)]
  rfl

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : Fin 2 → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → State 2 → Ω → State 2}

/- The pathwise data of a two-species path from an interior start, almost surely. -/
theorem ae_pathData (hB : ∀ k, IsBrownianReal (B k) P) (hX : IsFoodChain P a Γ B X)
    {x : State 2} (hx : x ∈ openOrthant 2) :
    ∀ᵐ ω ∂P,
      let y₀ := fun t : ℝ≥0 => X t x ω 0
      let y₁ := fun t : ℝ≥0 => X t x ω 1
      let w₀ := fun t : ℝ≥0 => ∑ l : Fin 2, Γ l 0 * B l t ω
      let w₁ := fun t : ℝ≥0 => ∑ l : Fin 2, Γ l 1 * B l t ω
      Continuous y₀ ∧ Continuous y₁ ∧ (∀ t, 0 < y₀ t) ∧ (∀ t, 0 < y₁ t) ∧ Continuous w₀ ∧
        TwoSpeciesRates.GrowthProp w₀ ∧ TwoSpeciesRates.GrowthProp w₁ ∧
        (∀ t : ℝ≥0, Real.log (y₀ t) = Real.log (y₀ 0) +
          (∫ u in (0:ℝ)..(t:ℝ), (preyGrowth a Γ - a.selfLimitation * y₀ u.toNNReal -
            a.attack 0 * y₁ u.toNNReal)) + w₀ t) ∧
        (∀ t : ℝ≥0, Real.log (y₁ t) = Real.log (y₁ 0) +
          (∫ u in (0:ℝ)..(t:ℝ), (-predatorDeath a Γ 1 + a.efficiency 1 * y₀ u.toNNReal)) +
            w₁ t) := by
  have hxc : x ∈ closedOrthant 2 := fun k => (hx k).le
  have hcont : ∀ᵐ ω ∂P, ∀ l, Continuous (fun t => B l t ω) := by
    rw [ae_all_iff]; exact fun l => (hB l).cont
  have hG0 := BrownianGrowth.ae_eventually_abs_sum_le hB (fun l => Γ l 0)
  have hG1 := BrownianGrowth.ae_eventually_abs_sum_le hB (fun l => Γ l 1)
  filter_upwards [hX.2.2 x hxc, hcont, hG0, hG1] with ω hω hBc hg0 hg1
  obtain ⟨hpath, h0, hcoord⟩ := hω
  refine ⟨(continuous_apply 0).comp hpath, (continuous_apply 1).comp hpath,
    fun t => ((hcoord t 0).2 (hx 0)).1, fun t => ((hcoord t 1).2 (hx 1)).1,
    continuous_finsetSum _ fun l _ => continuous_const.mul (hBc l), hg0, hg1, ?_, ?_⟩
  · intro t
    have := ((hcoord t 0).2 (hx 0)).2
    simp only [h0]
    rw [this]
    congr 2
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [logDrift_zero]
  · intro t
    have := ((hcoord t 1).2 (hx 1)).2
    simp only [h0]
    rw [this]
    congr 2
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [logDrift_one]

omit [MeasurableSpace Ω] in
theorem logRate_eq (x : State 2) (ω : Ω) (k : Fin 2) :
    logRate X x ω k.val = TwoSpeciesRates.rate (fun t => X t x ω k) := by
  funext t
  simp [logRate, TwoSpeciesRates.rate, FoodChainEq.coordinate_of_lt _ k.isLt]

/- **Two species, prey not viable: logarithmic rates.** -/
theorem logRate_prey_not_viable (ha : a.Positive) (hB : ∀ k, IsBrownianReal (B k) P)
    (hX : IsFoodChain P a Γ B X) (hI : invasion a Γ 1 ≤ 0) :
    ∀ x ∈ openOrthant 2, ∀ᵐ ω ∂P,
      Tendsto (logRate X x ω 0) atTop (𝓝 (preyGrowth a Γ)) ∧
      Tendsto (logRate X x ω 1) atTop (𝓝 (-predatorDeath a Γ 1)) := by
  intro x hx
  filter_upwards [ae_pathData hB hX hx] with ω h
  obtain ⟨c0, c1, p0, p1, wc, g0, g1, e0, e1⟩ := h
  have hc : preyGrowth a Γ ≤ 0 := by simpa [invasion] using hI
  have := TwoSpeciesRates.prey_not_viable (FoodChainEq.selfLimitation_pos ha)
    (ha.2.2.2.1 0 (by simp)) (ha.2.2.1 1 (by simp))
    (FoodChainEq.predatorDeath_pos ha Γ (show 1 < 2 by norm_num)) c0 c1 p0 p1 wc g0 g1 e0 e1 hc
  refine ⟨?_, ?_⟩
  · have h := logRate_eq (X := X) x ω 0; simp only [Fin.val_zero] at h; rw [h]; exact this.1
  · have h := logRate_eq (X := X) x ω 1; simp only [Fin.val_one] at h; rw [h]; exact this.2.1

/- **Two species, prey viable and predator not invading: logarithmic rate of the predator.** -/
theorem logRate_predator_not_invading (ha : a.Positive) (hB : ∀ k, IsBrownianReal (B k) P)
    (hX : IsFoodChain P a Γ B X) (hI1 : 0 < invasion a Γ 1) (hI2 : invasion a Γ 2 < 0) :
    ∀ x ∈ openOrthant 2, ∀ᵐ ω ∂P, Tendsto (logRate X x ω 1) atTop (𝓝 (invasion a Γ 2)) := by
  intro x hx
  filter_upwards [ae_pathData hB hX hx] with ω h
  obtain ⟨c0, c1, p0, p1, wc, g0, g1, e0, e1⟩ := h
  have hc : 0 < preyGrowth a Γ := by simpa [invasion] using hI1
  rw [invasion_two ha] at hI2 ⊢
  have := TwoSpeciesRates.prey_viable_predator_not_invading (FoodChainEq.selfLimitation_pos ha)
    (ha.2.2.2.1 0 (by simp)) (ha.2.2.1 1 (by simp))
    (FoodChainEq.predatorDeath_pos ha Γ (show 1 < 2 by norm_num)) c0 c1 p0 p1 wc g0 g1 e0 e1 hc hI2
  have h := logRate_eq (X := X) x ω 1; simp only [Fin.val_one] at h; rw [h]; exact this.1

end Domains.Biology.Ecology.StochasticFoodChain.FoodChainTwo
end
