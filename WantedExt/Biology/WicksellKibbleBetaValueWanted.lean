/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Distributions.GammaLIntegral
public import MathlibExt.Probability.Distributions.WicksellKibble
public import Mathlib.Probability.HasLaw

/-! # Beta-value density under the Wicksell–Kibble bivariate gamma law -/

@[expose] public section

namespace WantedExt.Biology.WicksellKibbleBetaValueWanted

open MeasureTheory ProbabilityTheory
open ProbabilityTheory.WicksellKibble (jointPDF ratioPDFReal)
open scoped ENNReal BigOperators

/-- For methylated and unmethylated intensities with the Wicksell–Kibble bivariate
gamma law `ProbabilityTheory.WicksellKibble.jointPDF` with common shape `α`, rates
`rateM, rateU` and correlation parameter `ρ`, `b = M / (M + U)` lies in `(0, 1)` almost surely
and has Lebesgue density `ratioPDFReal α θ ρ` with `θ = rateM / rateU`. The marginals have gamma
shape `α` and rates `rateM, rateU`, their Pearson correlation is `ρ`, and `θ = E[U] / E[M]`. In
terms of the rates this density is the source's Eq. (9) (`ratioPDFReal_eq_rates`).

`HasLaw` includes almost-everywhere measurability and equality of the pushforward
measure. Positivity of the intensities follows almost surely from the joint support.
The gamma moment prerequisite is `ProbabilityTheory.lintegral_gammaPDF_mul_rpow`.

Boundary context from the source: as `ρ → 0`, the density recovers the ratio law of
independent gammas with common shape; when their rates are also equal, this is
`ProbabilityTheory.betaMeasure α α`. These limiting remarks are not additional
conclusions of this wanted statement, whose correlation parameter is strictly positive.

Source: L. Weinhold, S. Wahl, S. Pechlivanis, P. Hoffmann and M. Schmid,
"A statistical model for the analysis of beta values in DNA methylation studies",
BMC Bioinformatics 17 (2016), 480, Propositions 1–2, Equations (6)–(10),
https://doi.org/10.1186/s12859-016-1347-4. -/
public theorem_wanted betaValue_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (M U : Ω → ℝ)
    (α rateM rateU ρ : ℝ) (hα : 0 < α) (hrateM : 0 < rateM) (hrateU : 0 < rateU)
    (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    (hMU : HasLaw (fun ω => (M ω, U ω)) (volume.withDensity (jointPDF α rateM rateU ρ)) P) :
    (∀ᵐ ω ∂P, 0 < M ω ∧ 0 < U ω ∧
      0 < M ω / (M ω + U ω) ∧ M ω / (M ω + U ω) < 1) ∧
    HasLaw M (gammaMeasure α rateM) P ∧
    HasLaw U (gammaMeasure α rateU) P ∧
    covariance M U P / Real.sqrt (variance M P * variance U P) = ρ ∧
    HasLaw (fun ω => M ω / (M ω + U ω))
      (volume.withDensity fun b => ENNReal.ofReal (ratioPDFReal α (rateM / rateU) ρ b)) P ∧
    rateM / rateU = (∫ ω, U ω ∂P) / (∫ ω, M ω ∂P)

end WantedExt.Biology.WicksellKibbleBetaValueWanted
