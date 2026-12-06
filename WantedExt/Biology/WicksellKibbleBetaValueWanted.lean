/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Distributions.GammaLIntegral
public import Mathlib.Probability.HasLaw

/-! # Beta-value density under the Wicksell–Kibble bivariate gamma law -/

@[expose] public section

namespace WantedExt.Biology.WicksellKibbleBetaValueWanted

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

/-- The modified Bessel function of the first kind with real order `ν > -1`, defined
by its power series on positive arguments and set to zero elsewhere. -/
noncomputable def modifiedBesselIReal (ν x : ℝ) : ℝ :=
  if 0 < x then
    ∑' k : ℕ, (x / 2) ^ (2 * (k : ℝ) + ν) /
      ((k.factorial : ℝ) * Real.Gamma ((k : ℝ) + ν + 1))
  else 0

/-- The Wicksell–Kibble law with common shape `α`, rates `rateM, rateU`, and correlation
parameter `ρ`, given by its Lebesgue density on the positive quadrant. Its probability
interpretation requires `α, rateM, rateU > 0` and `0 < ρ < 1`. -/
noncomputable def wicksellKibbleMeasure (α rateM rateU ρ : ℝ) : Measure (ℝ × ℝ) :=
  volume.withDensity fun p => ENNReal.ofReal (if 0 < p.1 ∧ 0 < p.2 then
    (rateM * rateU) ^ α / ((1 - ρ) * Real.Gamma α) *
      (p.1 * p.2 / (ρ * rateM * rateU)) ^ ((α - 1) / 2) *
      Real.exp (-(rateM * p.1 + rateU * p.2) / (1 - ρ)) *
      modifiedBesselIReal (α - 1) (2 * Real.sqrt (ρ * rateM * rateU * p.1 * p.2) / (1 - ρ))
    else 0)

/-- The proposed beta-value density, supported on `(0, 1)`, with
`L(b) = rateM * b + rateU * (1 - b)`. The formula also defines its value at `ρ = 0`. -/
noncomputable def betaValuePDFReal (α rateM rateU ρ b : ℝ) : ℝ :=
  if 0 < b ∧ b < 1 then
    let L := rateM * b + rateU * (1 - b)
    Real.Gamma (2 * α) / Real.Gamma α ^ 2 *
      (rateM * rateU) ^ α * (1 - ρ) ^ α * (b * (1 - b)) ^ (α - 1) *
      L / (L ^ 2 - 4 * ρ * rateM * rateU * b * (1 - b)) ^ (α + (1 : ℝ) / 2)
  else 0

/-- The same proposed density in terms of the rate ratio `θ`, with
`L(b) = (θ - 1) * b + 1`, and zero outside `(0, 1)`. -/
noncomputable def betaValueThetaPDFReal (α θ ρ b : ℝ) : ℝ :=
  if 0 < b ∧ b < 1 then
    let L := (θ - 1) * b + 1
    Real.Gamma (2 * α) / Real.Gamma α ^ 2 *
      θ ^ α * (1 - ρ) ^ α * (b * (1 - b)) ^ (α - 1) *
      L / (L ^ 2 - 4 * ρ * θ * b * (1 - b)) ^ (α + (1 : ℝ) / 2)
  else 0

/-- For methylated and unmethylated intensities with the Wicksell–Kibble bivariate
gamma law, `b = M / (M + U)` lies in `(0, 1)` almost surely and has Lebesgue density
`betaValuePDFReal α rateM rateU ρ`. The marginals have gamma shape `α` and rates `rateM, rateU`,
and their Pearson correlation is `ρ`. The density depends on the rates only through
`θ = rateM / rateU = E[U] / E[M]`, giving `betaValueThetaPDFReal α θ ρ`.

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
    (hMU : HasLaw (fun ω => (M ω, U ω)) (wicksellKibbleMeasure α rateM rateU ρ) P) :
    (∀ᵐ ω ∂P, 0 < M ω ∧ 0 < U ω ∧
      0 < M ω / (M ω + U ω) ∧ M ω / (M ω + U ω) < 1) ∧
    HasLaw M (gammaMeasure α rateM) P ∧
    HasLaw U (gammaMeasure α rateU) P ∧
    covariance M U P / Real.sqrt (variance M P * variance U P) = ρ ∧
    HasLaw (fun ω => M ω / (M ω + U ω))
      (volume.withDensity fun b => ENNReal.ofReal (betaValuePDFReal α rateM rateU ρ b)) P ∧
    rateM / rateU = (∫ ω, U ω ∂P) / (∫ ω, M ω ∂P) ∧
    (∀ b : ℝ, betaValuePDFReal α rateM rateU ρ b =
      betaValueThetaPDFReal α (rateM / rateU) ρ b)

end WantedExt.Biology.WicksellKibbleBetaValueWanted
