/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.BranchingProcess.GaltonWatson
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Exact free-site branching for monogamous dynamic partnerships

This module states the symbolic `n = 1` limiting branching law. It contains no calibrated
parameters or operational conclusions.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.FreeBindingSiteBranchingWanted

open MeasureTheory Set
open MathlibExt.Probability

/-- The stationary fraction of free binding sites. -/
noncomputable def freeFraction (ρ σ : ℝ) : ℝ :=
  (-σ + Real.sqrt (σ ^ 2 + 4 * ρ * σ)) / (2 * ρ)

/-- The naive individual-offspring reproduction number when every individual has one binding
site. -/
noncomputable def naiveReproduction (μ σ β F : ℝ) : ℝ :=
  β * (1 - F) * (σ + μ) ^ 2 /
    (μ * (σ + μ + μ * F) * (β + σ + 2 * μ))

/-- Probability that one free infected binding site produces no free infected sites. -/
noncomputable def pZero (μ σ β F : ℝ) : ℝ :=
  μ * (σ + μ + (β + μ) * F) /
    ((σ * (1 - F) + μ) * (β + σ + 2 * μ))

/-- Probability that one free infected binding site produces two free infected sites. -/
noncomputable def pTwo (μ σ β F : ℝ) : ℝ :=
  σ * β * (σ + μ) * (1 - F) /
    ((σ * (1 - F) + μ) * (σ + 2 * μ) * (β + σ + 2 * μ))

/-- Probability that one free infected binding site produces one free infected site. -/
noncomputable def pOne (μ σ β F : ℝ) : ℝ :=
  1 - pZero μ σ β F - pTwo μ σ β F

/-- The offspring law of the exact free-site Galton–Watson process. -/
noncomputable def offspringLaw (μ σ β F : ℝ) : Measure ℕ :=
  ENNReal.ofReal (pZero μ σ β F) • Measure.dirac 0 +
    ENNReal.ofReal (pOne μ σ β F) • Measure.dirac 1 +
    ENNReal.ofReal (pTwo μ σ β F) • Measure.dirac 2

/-- The probability-generating polynomial of the exact free-site offspring law. -/
noncomputable def offspringPgf (μ σ β F s : ℝ) : ℝ :=
  pZero μ σ β F + pOne μ σ β F * s + pTwo μ σ β F * s ^ 2

/-- The mean offspring number of the exact free-site process. -/
noncomputable def exactThreshold (μ σ β F : ℝ) : ℝ :=
  (σ + μ) ^ 2 * (σ + 2 * μ + 2 * β) * (1 - F) /
    ((σ * (1 - F) + μ) * (σ + 2 * μ) * (β + σ + 2 * μ))

/-- The extinction probability of the exact free-site process. -/
noncomputable def exactExtinction (μ σ β F : ℝ) : ℝ :=
  min 1 (μ * (σ + 2 * μ) * (σ + μ + (β + μ) * F) /
    (σ * β * (σ + μ) * (1 - F)))

/-- The extinction probability supplied by the naive individual-offspring approximation in the
supercritical case. -/
noncomputable def naiveExtinction (μ σ R₀ : ℝ) : ℝ :=
  1 / R₀ - μ * (R₀ - 1) / ((σ + μ) * R₀)

/-- Data of the exact symbolic free-site branching law. The law is concentrated on `0`, `1`, and
`2`; its Galton–Watson mean, probability-generating function, and extinction probability have the
closed forms in Lashari and Trapman. The final fields compare its extinction probability with the
naive individual-offspring approximation. -/
structure ModelData (μ σ β ρ : ℝ) where
  F : ℝ
  free_fraction_eq : F = freeFraction ρ σ
  free_fraction_mem : F ∈ Ioo 0 1
  stationarity : ρ * F ^ 2 = σ * (1 - F)
  probabilityMeasure : IsProbabilityMeasure (offspringLaw μ σ β F)
  mass_zero : (offspringLaw μ σ β F).real {0} = pZero μ σ β F
  mass_one : (offspringLaw μ σ β F).real {1} = pOne μ σ β F
  mass_two : (offspringLaw μ σ β F).real {2} = pTwo μ σ β F
  mass_other : ∀ k : ℕ, 2 < k → (offspringLaw μ σ β F).real {k} = 0
  mean_eq : GaltonWatson.mean (offspringLaw μ σ β F) =
    ENNReal.ofReal (exactThreshold μ σ β F)
  extinction_isLeast : IsLeast
    {s : ℝ | s ∈ Icc 0 1 ∧ offspringPgf μ σ β F s = s}
    (exactExtinction μ σ β F)
  extinction_eq : GaltonWatson.extinctionProb (offspringLaw μ σ β F) =
    exactExtinction μ σ β F
  extinction_via_naive : exactExtinction μ σ β F =
    min 1 (1 / naiveReproduction μ σ β F -
      μ * (naiveReproduction μ σ β F - 1) /
        (σ * naiveReproduction μ σ β F))
  naive_comparison : 1 < naiveReproduction μ σ β F →
    naiveExtinction μ σ (naiveReproduction μ σ β F) =
      exactExtinction μ σ β F +
        μ ^ 2 * (naiveReproduction μ σ β F - 1) /
          (σ * (σ + μ) * naiveReproduction μ σ β F) ∧
      exactExtinction μ σ β F <
        naiveExtinction μ σ (naiveReproduction μ σ β F)

/-- **Exact free-binding-site branching process for monogamous partnerships.** For positive
partnership-formation, separation, departure, and transmission rates, let `F` be the stationary
free-site fraction. In the `n = 1` limiting process, distinct free infected binding sites reproduce
independently with offspring in `{0, 1, 2}` and probabilities `pZero`, `pOne`, and `pTwo`. The
result supplies the resulting Galton–Watson law, its mean `exactThreshold`, its extinction
probability `exactExtinction`, and the strict comparison with the naive individual-offspring
extinction probability when that approximation is supercritical.

All quantities are symbolic. In particular, this statement does not select epidemiological
parameters or prescribe an intervention.

Source: A. A. Lashari and P. Trapman, "Branching process approach for epidemics in dynamic
partnership network", Journal of Mathematical Biology 76 (2018), 265–294,
https://doi.org/10.1007/s00285-017-1147-0, Lemma 1, Eqs. (1)–(5), (7)–(9), and Section 3. -/
def_wanted exact_free_site_branching_process (μ σ β ρ : ℝ)
    (hμ : 0 < μ) (hσ : 0 < σ) (hβ : 0 < β) (hρ : 0 < ρ) :
    ModelData μ σ β ρ

end WantedExt.Biology.Epidemiology.FreeBindingSiteBranchingWanted
