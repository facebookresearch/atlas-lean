/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-!
# The Rossi-Hansberg–Wright urban growth model

E. Rossi-Hansberg and M. L. J. Wright, "Urban structure and growth", *Review of Economic
Studies* 74 (2007), no. 2, 597–624, doi:10.1111/j.1467-937X.2007.00432.x, read in the published
text as posted by the first author, build a growth model whose cities trade commuting costs
against an industry-specific external effect.

This module carries the geometry of a city from §2.1, pp. 601–602, with the two integral
identities proved, and the production, accumulation and developer definitions from §§2.2–2.4,
pp. 602–605.

A city is monocentric: production happens at the central business district, every resident
occupies one unit of land around it, and commuting costs `τ` per unit of distance in units of
the city's output. Rents make residents indifferent across locations and vanish at the edge, so
in a city of radius `z̄` the rent at distance `z` is `R z = τ (z̄ - z)`; a city of population `Ñ`
has radius `(Ñ/π)^(1/2)`, since the land between `z` and `z + dz` measures `2π z dz`.
-/

namespace Domains.Economics.Urban.UrbanGrowthModel

open MeasureTheory intervalIntegral

/-- The radius of a city of population `Ñ`, each resident occupying one unit of land. -/
noncomputable def cityRadius (N : ℝ) : ℝ := (N / Real.pi) ^ (1 / 2 : ℝ)

/-- The rent at distance `z` from the centre of a city of radius `z̄`, at commuting cost `τ` per
unit of distance: `R z = τ (z̄ - z)`, which vanishes at the edge. -/
noncomputable def rent (τ zb z : ℝ) : ℝ := τ * (zb - z)

/-- The constant `b = 2 π^(-1/2) τ / 3` of the source. -/
noncomputable def costConstant (τ : ℝ) : ℝ := 2 * Real.pi ^ (-(1 : ℝ) / 2) * τ / 3

/-- Total rents in a city of radius `z̄`, the integral of the rent over the land. -/
noncomputable def totalRents (τ zb : ℝ) : ℝ := ∫ z in (0 : ℝ)..zb, 2 * Real.pi * z * rent τ zb z

/-- Total commuting costs in a city of radius `z̄`. -/
noncomputable def totalCommutingCosts (τ zb : ℝ) : ℝ := ∫ z in (0 : ℝ)..zb, 2 * Real.pi * z * (τ * z)

/-- Total rents in a city of radius `z̄` are `π τ z̄³ / 3`. -/
theorem totalRents_eq (τ zb : ℝ) : totalRents τ zb = Real.pi * τ * zb ^ 3 / 3 := by
  have h : ∀ z : ℝ, 2 * Real.pi * z * rent τ zb z
      = 2 * Real.pi * τ * zb * z - 2 * Real.pi * τ * z ^ 2 := by
    intro z; simp only [rent]; ring
  simp only [totalRents, h]
  rw [intervalIntegral.integral_sub]
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_id, integral_pow]
    simp
    ring
  · exact (intervalIntegral.intervalIntegrable_id).const_mul _
  · exact ((intervalIntegral.intervalIntegrable_pow 2)).const_mul _

/-- Total commuting costs in a city of radius `z̄` are `2 π τ z̄³ / 3`, twice the total rents. -/
theorem totalCommutingCosts_eq (τ zb : ℝ) :
    totalCommutingCosts τ zb = 2 * Real.pi * τ * zb ^ 3 / 3 := by
  have h : ∀ z : ℝ, 2 * Real.pi * z * (τ * z) = 2 * Real.pi * τ * z ^ 2 := by
    intro z; ring
  simp only [totalCommutingCosts, h]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  simp
  ring

/-- Commuting costs are twice the rents, in a city of any radius. -/
theorem totalCommutingCosts_eq_two_mul_totalRents (τ zb : ℝ) :
    totalCommutingCosts τ zb = 2 * totalRents τ zb := by
  rw [totalCommutingCosts_eq, totalRents_eq]; ring

/-- A firm's output in industry `j`: the Cobb–Douglas form
`Ã k^β h^α (u n)^(1-α-β)` of the source, in productivity `Ã`, industry-specific physical capital
`k`, human capital `h`, workers `n` and the fraction `u` of their time spent at work. -/
noncomputable def output (A k h u n α β : ℝ) : ℝ :=
  A * k ^ β * h ^ α * (u * n) ^ (1 - α - β)

/-- The local external effect on productivity, `Ã = A H̃^γ Ñ^ε`, in the city's total human
capital `H̃` and total workers `Ñ`: the source's knowledge spillover, taken as given by firms. -/
noncomputable def productivity (A H N γ ε : ℝ) : ℝ := A * H ^ γ * N ^ ε

/-- Industry-specific physical capital accumulates log-linearly, `K' = K^ω X^(1-ω)`, from
investment `X` in that industry's good. -/
noncomputable def nextCapital (K X ω : ℝ) : ℝ := K ^ ω * X ^ (1 - ω)

/-- Human capital accumulates as `H' = H (B₀ + (1 - u) B₁)`, with the time not spent working
devoted to accumulating it. -/
noncomputable def nextHumanCapital (H u B₀ B₁ : ℝ) : ℝ := H * (B₀ + (1 - u) * B₁)

/-- A household's period payoff, `N ∑ⱼ log (Cⱼ / N)` over the industries, for a household of `N`
members consuming `C j` of good `j`. -/
noncomputable def periodUtility {J : Type*} [Fintype J] (N : ℝ) (C : J → ℝ) : ℝ :=
  N * ∑ j, Real.log (C j / N)

end Domains.Economics.Urban.UrbanGrowthModel
