/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.CaputoFabrizioSIS

/-!
# Tests for the Caputo–Fabrizio SIS model

* **Non-vacuity.** The parameters `M = 1`, `α = 1/2`, `β = 2`, `γ = 1/2` satisfy the standing
  assumptions with `(S₀, I₀) = (1, 3)`, and the constant pair `S ≡ 1`, `I ≡ 3` solves both the
  first-order system and the Caputo–Fabrizio system: `F(1, 3) = 0`. With `I₀ = 0`, the constant
  `I ≡ 0` solves the scalar equation.
* **Recovering the order needs `I₀ ≠ E_α`.** For the constant solution above, `I₀ = 3` is the
  endemic level and the total population stays at `N₀ = 4`; the formula for the order with
  `N_∞ = N₀` returns `1`, not `α = 1/2`.
* **Strict increase of the total population can fail.** For `M = 1`, `α = 1/2`, `β = 2`,
  `γ = 1/2`, `S₀ = 1` and `I₀ = 1/100`, the standing assumptions hold, `β / γ > 1` and
  `I₀ < E_α`, but `(M - α) + (1 - α) (γ + β (I₀ - S₀) / (S₀ + I₀)) < 0`.
* **The function `g` at order `1/2`.** For the equilibrium data `(1, 3)` above, `P(1, 3) = 5/2`
  and `g(3) = 1`, the initial susceptible population.
* **The case `α = 1`.** `g(x) = S₀ + I₀ - x`.
-/

namespace DomainsTest.Biology.Epidemiology.CaputoFabrizioSIS

open Domains.Biology.Epidemiology.CaputoFabrizioSIS
open MeasureTheory Set MetaMathlibExt

/-- A constant function is absolutely continuous on every interval. -/
theorem absolutelyContinuousOnInterval_const (c a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun _ : ℝ => c) a b :=
  (LipschitzWith.const (α := ℝ) c).lipschitzOnWith.absolutelyContinuousOnInterval

/-- The standing assumptions hold for `M = 1`, `α = 1/2`, `β = 2`, `γ = 1/2` and
`(S₀, I₀) = (1, 3)`. -/
theorem assumptions_equilibrium : Assumptions 1 (1 / 2) 2 (1 / 2) 1 3 where
  order_lt_one := by norm_num
  infection_pos := by norm_num
  recovery_pos := by norm_num
  susceptible_nonneg := by norm_num
  infected_nonneg := by norm_num
  total_pos := by norm_num
  recovery_lt := by norm_num
  order_le_scaling := by norm_num

/-- `(1, 3)` is an equilibrium: `F(1, 3) = 2 · 1 / 4 - 1/2 = 0`. -/
theorem netRate_equilibrium : netRate 2 (1 / 2) 1 3 = 0 := by
  norm_num [netRate]

/-- The constant pair `(1, 3)` solves the first-order system. -/
theorem isFirstOrderSolution_equilibrium :
    IsFirstOrderSolution 1 (1 / 2) 2 (1 / 2) 1 3 (fun _ => 1) (fun _ => 3) where
  susceptible_zero := rfl
  infected_zero := rfl
  absolutelyContinuous_susceptible _ _ := absolutelyContinuousOnInterval_const 1 0 _
  absolutelyContinuous_infected _ _ := absolutelyContinuousOnInterval_const 3 0 _
  absolutelyContinuous_flux _ _ := absolutelyContinuousOnInterval_const _ 0 _
  hasDerivAt := ae_of_all _ fun t => by
    simp only [netRate_equilibrium, zero_mul]
    exact ⟨hasDerivAt_const t 3, 0, 0, hasDerivAt_const t 1, hasDerivAt_const t 0, by norm_num⟩

/-- The constant pair `(1, 3)` solves the Caputo–Fabrizio system. -/
theorem isCaputoFabrizioSolution_equilibrium :
    IsCaputoFabrizioSolution 1 (1 / 2) 2 (1 / 2) 1 3 (fun _ => 1) (fun _ => 3) where
  susceptible_zero := rfl
  infected_zero := rfl
  absolutelyContinuous_susceptible _ _ := absolutelyContinuousOnInterval_const 1 0 _
  absolutelyContinuous_infected _ _ := absolutelyContinuousOnInterval_const 3 0 _
  caputoFabrizioDeriv_susceptible t _ := by
    rw [caputoFabrizioDeriv_const]
    norm_num [netRate]
  hasDerivAt_infected := ae_of_all _ fun t => by
    simpa only [netRate_equilibrium, zero_mul] using hasDerivAt_const t (3 : ℝ)

/-- With `I₀ = 0`, the constant `I ≡ 0` solves the scalar equation. -/
theorem isReducedSolution_zero (M α β γ P : ℝ) :
    IsReducedSolution M α β γ P 0 (fun _ => 0) where
  infected_zero := rfl
  absolutelyContinuous _ _ := absolutelyContinuousOnInterval_const 0 0 _
  hasDerivAt := ae_of_all _ fun t => by
    simpa [reducedField] using hasDerivAt_const t (0 : ℝ)

/-- At the equilibrium `(1, 3)` the initial infected population is the endemic level. -/
theorem endemicLevel_equilibrium :
    endemicLevel 1 (1 / 2) 2 (1 / 2) (conservedQuantity 1 (1 / 2) 2 (1 / 2) 1 3) = 3 := by
  norm_num [endemicLevel, conservedQuantity]

/-- For the constant solution, `N_∞ = N₀ = 4`, and the formula for the order returns `1`, not
`α = 1/2`: the formula needs `I₀ ≠ E_α`. -/
example :
    1 - (4 - (1 + 3)) * (1 + 3) * 2 /
      ((2 : ℝ) ^ 2 * 3 * 1 - 2 * (1 + 3) * (3 + 1 / 2 * 3 - 4) - 1 / 2 * (1 + 3) * 4) = 1 ∧
      (1 : ℝ) ≠ 1 / 2 := by
  norm_num

/-- The standing assumptions hold for `M = 1`, `α = 1/2`, `β = 2`, `γ = 1/2`, `S₀ = 1`,
`I₀ = 1/100`. -/
theorem assumptions_small_infected : Assumptions 1 (1 / 2) 2 (1 / 2) 1 (1 / 100) where
  order_lt_one := by norm_num
  infection_pos := by norm_num
  recovery_pos := by norm_num
  susceptible_nonneg := by norm_num
  infected_nonneg := by norm_num
  total_pos := by norm_num
  recovery_lt := by norm_num
  order_le_scaling := by norm_num

/-- For these parameters `β / γ > 1` and `I₀ < E_α`, but the condition for strict increase of the
total population on `[0, ∞)` fails. -/
example : 1 < (2 : ℝ) / (1 / 2) ∧
    (1 / 100 : ℝ) <
      endemicLevel 1 (1 / 2) 2 (1 / 2) (conservedQuantity 1 (1 / 2) 2 (1 / 2) 1 (1 / 100)) ∧
    (1 : ℝ) - 1 / 2 + (1 - 1 / 2) * (1 / 2 + 2 * (1 / 100 - 1) / (1 + 1 / 100)) < 0 := by
  norm_num [endemicLevel, conservedQuantity]

/-- At order `1/2`, for the equilibrium data `(1, 3)`, `P(1, 3) = 5/2` and
`g(3) = (-27/8 + 5/4 + √(625/64)) / 1 = 1`. -/
example : susceptibleOfInfected 1 (1 / 2) 2 (1 / 2)
    (conservedQuantity 1 (1 / 2) 2 (1 / 2) 1 3) 3 = 1 := by
  have hP : conservedQuantity 1 (1 / 2) 2 (1 / 2) 1 3 = 5 / 2 := by
    norm_num [conservedQuantity]
  have hs : √(625 / 64 : ℝ) = 25 / 8 := by
    rw [show (625 / 64 : ℝ) = (25 / 8) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hP]
  norm_num [susceptibleOfInfected, hs]

/-- For `α = 1` and `M(1) = 1`, `g(x) = S₀ + I₀ - x`. -/
example : susceptibleOfInfected 1 1 2 (1 / 2) (conservedQuantity 1 1 2 (1 / 2) 1 3) 5 = -1 := by
  rw [susceptibleOfInfected_one 2 (1 / 2) (by norm_num : (0 : ℝ) ≤ 1 + 3) 5]
  norm_num

/-- The endemic level is positive for the second set of parameters. -/
example :
    0 < endemicLevel 1 (1 / 2) 2 (1 / 2) (conservedQuantity 1 (1 / 2) 2 (1 / 2) 1 (1 / 100)) :=
  assumptions_small_infected.endemicLevel_pos (by norm_num)

/-- The Caputo–Fabrizio solution `(1, 3)` has `F(S₀, I₀) I₀ = 0`. -/
example : netRate 2 (1 / 2) 1 3 * 3 = 0 :=
  isCaputoFabrizioSolution_equilibrium.netRate_mul_eq_zero

end DomainsTest.Biology.Epidemiology.CaputoFabrizioSIS
