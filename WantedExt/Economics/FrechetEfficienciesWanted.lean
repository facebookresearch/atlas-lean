/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Order.Interval.Set.Basic

@[expose] public section

namespace WantedExt.Economics.FrechetEfficienciesWanted

noncomputable def upstreamIntensity (m ζ : ℝ) : MeasureTheory.Measure ℝ :=
  (MeasureTheory.volume.restrict (Set.Ioi 0)).withDensity fun z =>
    ENNReal.ofReal (m * ζ * z ^ (-ζ - 1))

noncomputable def frechetCDF (θ ζ : ℝ) : ℝ → ℝ :=
  fun q => Real.exp (-θ * q ^ (-ζ))

noncomputable def SolvesFixedPoint (α m ζ : ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ q > 0, F q = Real.exp (-∫ z in Set.Ioi 0, (1 - F ((q / z) ^ (1 / α)))
    ∂(upstreamIntensity m ζ))

/-- **Which Fréchet distributions solve the efficiencies fixed-point equation.**
Let `0 < α < 1`, `m > 0` and `ζ > 0`. Let `ν = upstreamIntensity m ζ` be the
upstream-technique intensity measure on `(0, ∞)`: Lebesgue measure restricted to
`(0, ∞)` weighted by the density `m * ζ * z ^ (-ζ - 1)`, as in the source proof
(so `ν ((z, ∞)) = m * z ^ (-ζ)` for every `z > 0`). For `θ > 0`, the Fréchet
distribution function `F_θ = frechetCDF θ ζ` with `F_θ q = exp (-θ * q ^ (-ζ))`
satisfies the fixed-point equation `SolvesFixedPoint α m ζ F`, that is
`F q = exp (-∫ z in (0, ∞), (1 - F ((q / z) ^ (1 / α))) ∂ν)` for all `q > 0`,
if and only if `θ = (m * Real.Gamma (1 - α)) ^ ((1 - α)⁻¹)`.

Source: E. Oberfield, "A theory of input–output architecture", Econometrica
86(2):559–589, 2018, https://doi.org/10.3982/ECTA10731: Section 3, Assumption 2 and
the Fréchet solution of equation (12) (pp. 575–576). -/
theorem_wanted frechetEfficiencies_fixedPoint_iff
    (α m ζ θ : ℝ)
    (hα0 : 0 < α) (hα1 : α < 1)
    (hm : 0 < m) (hζ : 0 < ζ) (hθ : 0 < θ) :
    SolvesFixedPoint α m ζ (frechetCDF θ ζ)
      ↔ θ = (m * Real.Gamma (1 - α)) ^ ((1 - α)⁻¹)

end WantedExt.Economics.FrechetEfficienciesWanted
