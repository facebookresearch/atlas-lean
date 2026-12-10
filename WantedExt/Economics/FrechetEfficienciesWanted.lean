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
  fun q => if 0 < q then Real.exp (-θ * q ^ (-ζ)) else 0

noncomputable def SolvesFixedPoint (α m ζ : ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ q > 0, F q = Real.exp (-∫ z in Set.Ioi 0, (1 - F ((q / z) ^ (1 / α)))
    ∂(upstreamIntensity m ζ))

/-- **Which Fréchet distributions solve the efficiencies fixed-point equation.**
Let $0<\alpha<1$ and $m,\zeta,\theta>0$. On $(0,\infty)$ let $\nu$ have density
$m\zeta z^{-\zeta-1}$ with respect to Lebesgue measure. Let $F(q)=\exp(-\theta q^{-\zeta})$ for
$q>0$ and $F(q)=0$ otherwise. Then $F(q)=\exp(-\int_{(0,\infty)}[1-F((q/z)^{1/\alpha})]\,\nu(dz))$
for every $q>0$ if and only if $\theta=(m\Gamma(1-\alpha))^{1/(1-\alpha)}$.

Source: E. Oberfield, "A theory of input–output architecture", Econometrica
86(2):559–589, 2018, https://doi.org/10.3982/ECTA10731: Section 4, Assumption 2 and
the Fréchet solution of equation (12) of Section 3 (pp. 575–576). -/
theorem_wanted frechetEfficiencies_fixedPoint_iff
    (α m ζ θ : ℝ)
    (hα0 : 0 < α) (hα1 : α < 1)
    (hm : 0 < m) (hζ : 0 < ζ) (hθ : 0 < θ) :
    SolvesFixedPoint α m ζ (frechetCDF θ ζ)
      ↔ θ = (m * Real.Gamma (1 - α)) ^ ((1 - α)⁻¹)

end WantedExt.Economics.FrechetEfficienciesWanted
