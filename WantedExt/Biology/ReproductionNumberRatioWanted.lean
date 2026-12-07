/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.EulerLotka
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Reproduction-number ratio from a growth-rate difference

A resident variant and a new variant grow exponentially at rates `r₁` and
`r₂ = r₁ + Δr` with the same generation-interval distribution `g`. The
multiplicative transmission advantage `R₂ / R₁`, in general and for fixed and
gamma generation intervals, with the small-growth-rate approximation.
-/

@[expose] public section

namespace WantedExt.Biology.ReproductionNumberRatioWanted

open MeasureTheory ProbabilityTheory Asymptotics
open MathlibExt.Biology.Epidemiology.EulerLotka
open scoped Topology

/-- **Reproduction-number ratio from a growth-rate difference.** Let a resident
variant and a new variant grow exponentially at rates `r₁` and `r₂ = r₁ + Δr`,
sharing the same generation-interval distribution `g`, any probability distribution on the
real line whose moment generating function `M_g` is finite at `-r₁` and `-r₂`. By the
Euler–Lotka relation each reproduction number is `Rᵥ = 1 / M_g(-rᵥ)`, so the multiplicative
transmission advantage is `R₂ / R₁ = M_g(-r₁) / M_g(-r₂)`. For a fixed generation
interval `g = δ_T`, `T` any real number, this is `e ^ (Δr * T)`, independent of `r₁`. For
a gamma generation interval with shape `α > 0` and rate `β > 0` (mean
`T = α / β`), with `r₁, r₂ > -β`, the ratio is
`((1 + r₂ / β) / (1 + r₁ / β)) ^ α = exp (α * log ((β + r₂) / (β + r₁)))
= (1 + Δr / (β + r₁)) ^ α`, and the exponent satisfies
`α * log ((β + r₂) / (β + r₁)) - Δr * T = O (|Δr * T| * (|r₁| + |Δr|) / β)`
as `(r₁, Δr) → 0`, so the fixed-interval formula is a good approximation when
growth rates are small compared with `β`. For fixed `Δr ≠ 0` the gamma ratio
takes distinct values as `r₁` varies over its domain.

Sources: N. G. Davies, S. Abbott, R. C. Barnard, et al., "Estimated
transmissibility and impact of SARS-CoV-2 lineage B.1.1.7 in England", Science
372 (2021) eabg3055, "Measuring the new variant's growth rate" and Materials and methods,
"Competitive advantage and increased growth rate", https://doi.org/10.1126/science.abg3055;
J. Wallinga,
M. Lipsitch, "How generation intervals shape the relationship between growth
rates and reproductive numbers", Proc. R. Soc. B 274 (2007) 599–604,
https://doi.org/10.1098/rspb.2006.3754. -/
public theorem_wanted reproductionNumber_ratio :
    (∀ (g : Measure ℝ) [IsProbabilityMeasure g] (r₁ Δr : ℝ)
      (h₁ : Integrable (fun a => Real.exp (-r₁ * a)) g)
      (h₂ : Integrable (fun a => Real.exp (-(r₁ + Δr) * a)) g),
      reproductionNumber g (r₁ + Δr) / reproductionNumber g r₁
        = mgf id g (-r₁) / mgf id g (-(r₁ + Δr)))
    ∧ (∀ (T r₁ Δr : ℝ),
      reproductionNumber (Measure.dirac T) (r₁ + Δr)
          / reproductionNumber (Measure.dirac T) r₁
        = Real.exp (Δr * T))
    ∧ (∀ (α β r₁ Δr : ℝ) (hα : 0 < α) (hβ : 0 < β) (hr₁ : -β < r₁)
      (hr₂ : -β < r₁ + Δr),
      reproductionNumber (gammaMeasure α β) (r₁ + Δr)
          / reproductionNumber (gammaMeasure α β) r₁
        = ((1 + (r₁ + Δr) / β) / (1 + r₁ / β)) ^ α
      ∧ reproductionNumber (gammaMeasure α β) (r₁ + Δr)
          / reproductionNumber (gammaMeasure α β) r₁
        = Real.exp (α * Real.log ((β + (r₁ + Δr)) / (β + r₁)))
      ∧ reproductionNumber (gammaMeasure α β) (r₁ + Δr)
          / reproductionNumber (gammaMeasure α β) r₁
        = (1 + Δr / (β + r₁)) ^ α)
    ∧ (∀ (α β : ℝ) (hα : 0 < α) (hβ : 0 < β),
      (fun p : ℝ × ℝ => α * Real.log ((β + (p.1 + p.2)) / (β + p.1))
        - p.2 * (α / β))
        =O[𝓝 (0, 0)] fun p : ℝ × ℝ => |p.2 * (α / β)| * ((|p.1| + |p.2|) / β))
    ∧ (∀ (α β Δr : ℝ) (hα : 0 < α) (hβ : 0 < β) (hΔ : Δr ≠ 0),
      ∃ (r₁ r₁' : ℝ), -β < r₁ ∧ -β < r₁ + Δr ∧ -β < r₁' ∧ -β < r₁' + Δr
        ∧ reproductionNumber (gammaMeasure α β) (r₁ + Δr)
            / reproductionNumber (gammaMeasure α β) r₁
          ≠ reproductionNumber (gammaMeasure α β) (r₁' + Δr)
            / reproductionNumber (gammaMeasure α β) r₁')

end WantedExt.Biology.ReproductionNumberRatioWanted
