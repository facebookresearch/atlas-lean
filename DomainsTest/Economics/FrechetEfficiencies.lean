/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.FrechetEfficiencies
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # Tests for `WantedExt.Economics.FrechetEfficienciesWanted.frechetEfficiencies_fixedPoint_iff`

The measure `upstreamIntensity m ζ` gives `(z, ∞)` the mass `m z^(-ζ)` for `z > 0` and gives
`(-∞, 0]` none: it is the measure `ν` that the page describes by its tail. The Fréchet
distribution function vanishes off `(0, ∞)`.

For `α = 1/2` and `m = 1`, where `Γ(1/2) = √π`, the theorem says that `frechetCDF θ ζ` solves
the fixed-point equation exactly when `θ = π`, whatever `ζ > 0`: `frechetCDF π 2` solves it and
`frechetCDF 1 2` does not.
-/

namespace DomainsTest.Economics.FrechetEfficiencies

open MeasureTheory Set Real
open WantedExt.Economics.FrechetEfficienciesWanted

/-- The tail of the upstream intensity: `ν((z, ∞)) = m z^(-ζ)` for `z > 0`. -/
theorem upstreamIntensity_Ioi {m ζ z : ℝ} (hm : 0 ≤ m) (hζ : 0 < ζ) (hz : 0 < z) :
    upstreamIntensity m ζ (Ioi z) = ENNReal.ofReal (m * z ^ (-ζ)) := by
  rw [upstreamIntensity, withDensity_apply _ measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, Ioi_inter_Ioi, max_eq_left hz.le]
  have hlt : -ζ - 1 < -1 := by linarith
  have hint : IntegrableOn (fun y : ℝ => m * ζ * y ^ (-ζ - 1)) (Ioi z) :=
    (integrableOn_Ioi_rpow_of_lt hlt hz).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · congr 1
    rw [integral_const_mul, integral_Ioi_rpow_of_lt hlt hz, show -ζ - 1 + 1 = -ζ by ring]
    field_simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have : 0 < y := hz.trans hy
    positivity

/-- The upstream intensity puts no mass on `(-∞, 0]`. -/
theorem upstreamIntensity_Iic_zero (m ζ : ℝ) : upstreamIntensity m ζ (Iic 0) = 0 := by
  rw [upstreamIntensity, withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi, Ioc_self, Measure.restrict_empty,
    lintegral_zero_measure]

/-- With `m = 3` and `ζ = 2`, the mass beyond `z = 1` is `3`. -/
example : upstreamIntensity 3 2 (Ioi 1) = 3 := by
  rw [upstreamIntensity_Ioi (by norm_num) two_pos one_pos, one_rpow, mul_one, ENNReal.ofReal_ofNat]

example : frechetCDF 2 1 0 = 0 := by
  simp [frechetCDF]

example : frechetCDF 2 1 (-1) = 0 := by
  norm_num [frechetCDF]

example : frechetCDF 2 1 1 = exp (-2) := by
  norm_num [frechetCDF]

/-- For `α = 1/2` and `m = 1`, the Fréchet distribution function with parameter `θ > 0` solves
the fixed-point equation exactly when `θ = (Γ(1/2))^2 = π`. -/
theorem solvesFixedPoint_half_one_iff {ζ θ : ℝ} (hζ : 0 < ζ) (hθ : 0 < θ) :
    SolvesFixedPoint (1 / 2) 1 ζ (frechetCDF θ ζ) ↔ θ = π := by
  rw [frechetEfficiencies_fixedPoint_iff (1 / 2) 1 ζ θ (by norm_num) (by norm_num) one_pos hζ hθ,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Gamma_one_half_eq, one_mul,
    show (1 / 2 : ℝ)⁻¹ = 2 by norm_num, rpow_two, sq_sqrt pi_pos.le]

example : SolvesFixedPoint (1 / 2) 1 2 (frechetCDF π 2) :=
  (solvesFixedPoint_half_one_iff two_pos pi_pos).2 rfl

example : ¬ SolvesFixedPoint (1 / 2) 1 2 (frechetCDF 1 2) := by
  rw [solvesFixedPoint_half_one_iff two_pos one_pos]
  exact fun h => by linarith [two_le_pi]

end DomainsTest.Economics.FrechetEfficiencies
