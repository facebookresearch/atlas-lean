/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Order.Filter.Extr

@[expose] public noncomputable section

namespace WantedExt.Biology.JointAnalysisWanted

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

/-- Joint statistic when the first stage supplies information fraction `π`. -/
def jointStatistic (π z₁ z₂ : ℝ) : ℝ :=
  Real.sqrt π * z₁ + Real.sqrt (1 - π) * z₂

/-- Bivariate standard normal law of the first-stage and joint statistics under the null,
with correlation `√π`, for `0 < π < 1`. -/
abbrev jointNullLaw (π : ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  multivariateGaussian 0 (Matrix.of fun i j : Fin 2 => if i = j then 1 else Real.sqrt π)

/-- Significance requires passing both the first-stage and joint thresholds. -/
def rejectionRegion (c₁ c₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | c₁ < |z 0| ∧ c₂ < |z 1|}

/-- Nonnegative joint thresholds solving the bivariate normal type-I error equation.
The set may be empty for an infeasible target. -/
def calibratedThresholds (π c₁ α : ℝ) : Set ℝ :=
  {c₂ | 0 ≤ c₂ ∧ (jointNullLaw π).real (rejectionRegion c₁ c₂) = α}

/-- Markers genotyped in stage two: precisely those passing the first-stage gate. -/
def passingMarkers (M : ℕ) (c₁ : ℝ) (z₁ : Fin M → ℝ) : Finset (Fin M) :=
  Finset.univ.filter fun i => c₁ < |z₁ i|

/-- Realized genotyping cost for stage sizes `n₁`, `n₂` and per-genotype costs `κ₁`, `κ₂`. -/
def genotypingCost (M : ℕ) (n₁ n₂ κ₁ κ₂ c₁ : ℝ) (z₁ : Fin M → ℝ) : ℝ :=
  M * n₁ * κ₁ + (passingMarkers M c₁ z₁).card * n₂ * κ₂

/-- Design coordinates: stage-one case fraction, control fraction, first-stage threshold,
and joint threshold. Equal allocation means `d 0 = d 1 = π`. -/
abbrev Design := Fin 4 → ℝ

/-- Admissible allocations and thresholds. Equal fractions use bivariate standard normal
calibration; separate fractions use the supplied actual joint null law. -/
def feasibleDesigns (designs : Set Design) (α : ℝ)
    (nullLaw : Design → ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) : Set Design :=
  {d | d ∈ designs ∧ 0 < d 0 ∧ d 0 < 1 ∧ 0 < d 1 ∧ d 1 < 1 ∧ 0 ≤ d 2 ∧ 0 ≤ d 3 ∧
    (if d 0 = d 1 then jointNullLaw (d 0) else (nullLaw d).toMeasure).real
      (rejectionRegion (d 2) (d 3)) = α}

/-- Detection probability under a specified alternative joint law, including both gates. -/
def designPower
    (alternativeLaw : Design → ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)))
    (d : Design) : ℝ :=
  (alternativeLaw d).toMeasure.real (rejectionRegion (d 2) (d 3))

/-- Expected cost with separate case and control allocations. The stage-one law describes all
markers, including associated markers; no independence between markers is required.
Sample allocations are expressed as real sizes, with integer allocations as instances. -/
def designCost (M Ncases Ncontrols : ℕ) (κ₁ κ₂ : ℝ≥0)
    (stageOneLaw : Design → ProbabilityMeasure (Fin M → ℝ)) (d : Design) : ℝ :=
  ∫ z₁, genotypingCost M (Ncases * d 0 + Ncontrols * d 1)
    (Ncases * (1 - d 0) + Ncontrols * (1 - d 1)) κ₁ κ₂ (d 2) z₁
    ∂(stageOneLaw d).toMeasure

/-- Minimum-cost designs at required power `powerRequired`, among calibrated admissible designs.
Membership includes feasibility; existence of a minimizer is not asserted. -/
def minimumCostDesigns (M Ncases Ncontrols : ℕ) (κ₁ κ₂ : ℝ≥0)
    (designs : Set Design) (α powerRequired : ℝ)
    (nullLaw alternativeLaw : Design → ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)))
    (stageOneLaw : Design → ProbabilityMeasure (Fin M → ℝ)) : Set Design :=
  {d | d ∈ feasibleDesigns designs α nullLaw ∧ powerRequired ≤ designPower alternativeLaw d ∧
    IsMinOn (designCost M Ncases Ncontrols κ₁ κ₂ stageOneLaw)
      {e | e ∈ feasibleDesigns designs α nullLaw ∧ powerRequired ≤ designPower alternativeLaw e} d}

/-- Maximum-power designs within a cost budget, among calibrated admissible designs.
Membership includes feasibility; existence of a maximizer is not asserted. -/
def maximumPowerDesigns (M Ncases Ncontrols : ℕ) (κ₁ κ₂ : ℝ≥0)
    (designs : Set Design) (α budget : ℝ)
    (nullLaw alternativeLaw : Design → ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)))
    (stageOneLaw : Design → ProbabilityMeasure (Fin M → ℝ)) : Set Design :=
  {d | d ∈ feasibleDesigns designs α nullLaw ∧
    designCost M Ncases Ncontrols κ₁ κ₂ stageOneLaw d ≤ budget ∧
    IsMaxOn (designPower alternativeLaw)
      {e | e ∈ feasibleDesigns designs α nullLaw ∧
        designCost M Ncases Ncontrols κ₁ κ₂ stageOneLaw e ≤ budget} d}

/-- **Joint analysis for two-stage case–control association designs.** A fraction `π ∈ (0, 1)`
of cases and controls is genotyped at all `M` markers; `passingMarkers` selects exactly the markers
with `|Z₁| > c₁` for genotyping on the remaining fraction. With equal per-individual information,
`jointStatistic π Z₁ Z₂ = √π Z₁ + √(1 - π) Z₂`.

The hypotheses `hstage₁` and `hstage₂` supply the standard-normal null limits of the standardized
allele-frequency statistics in the large-sample regime; `hindependent` expresses independent
stage samples. `Z₂` is the latent statistic on the remaining sample, observed only after
stage-one selection. These explicit null regularity hypotheses avoid claiming normality for
arbitrary finite samples or dependent observations. Then `(Z₁, Zjoint)` converges to the bivariate
standard normal law with correlation `√π`, and the marker-wise rejection probability converges to
`P(|Z₁| > c₁, |Zjoint| > c₂)` under that law. Thus `calibratedThresholds π c₁ α` is the equation
for the joint threshold, with `α = 0.05 / M` as a possible target when `M > 0`.

The expected cost is `M n₁ κ₁ + E[number passing stage one] n₂ κ₂`. Measurability is explicit,
and `X₁` contains the first-stage statistics of all markers, including associated markers;
there is no independence assumption between markers. `minimumCostDesigns` and
`maximumPowerDesigns` specify the constrained cost and power objectives, with actual null,
alternative, and genome-wide stage-one laws supplied by the study model. Their `Design`
coordinates also permit separate stage-one case and control fractions. The search domain
`designs = {d | d 0 = d 1}` specifies equal allocation, while `designs = Set.univ` permits
separate fractions; integer stage sizes instantiate the real allocation sizes.

Sources: S. A. Stanhope and A. D. Skol, "Improved minimum cost and maximum power two stage
genome-wide association study designs", PLoS ONE 7 (2012), e42367,
https://doi.org/10.1371/journal.pone.0042367, Methods (statistics, critical values, cost and power
optimization); A. D. Skol, L. J. Scott, G. R. Abecasis and M. Boehnke, "Joint analysis is more
efficient than replication-based analysis for two-stage genome-wide association studies",
Nature Genetics 38 (2006), 209–213, https://doi.org/10.1038/ng1706. -/
public theorem_wanted jointAnalysis_twoStage {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (M : ℕ) (π c₁ c₂ : ℝ)
    (hπ₀ : 0 < π) (hπ₁ : π < 1) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (Z₁ Z₂ : ℕ → Ω → ℝ)
    (hmeas₁ : ∀ n, Measurable (Z₁ n)) (hmeas₂ : ∀ n, Measurable (Z₂ n))
    (hindependent : ∀ n, IndepFun (Z₁ n) (Z₂ n) P)
    (hstage₁ : TendstoInDistribution Z₁ atTop id (fun _ => P) (gaussianReal 0 1))
    (hstage₂ : TendstoInDistribution Z₂ atTop id (fun _ => P) (gaussianReal 0 1))
    (X₁ : Fin M → Ω → ℝ) (hmeasMarkers : ∀ i, Measurable (X₁ i))
    (n₁ n₂ : ℕ) (κ₁ κ₂ : ℝ≥0) :
    TendstoInDistribution
      (fun n ω => WithLp.toLp 2 ![Z₁ n ω, jointStatistic π (Z₁ n ω) (Z₂ n ω)])
      atTop id (fun _ => P) (jointNullLaw π) ∧
    Tendsto
      (fun n => P.real {ω | c₁ < |Z₁ n ω| ∧
        c₂ < |jointStatistic π (Z₁ n ω) (Z₂ n ω)|})
      atTop (𝓝 ((jointNullLaw π).real (rejectionRegion c₁ c₂))) ∧
    (∫ ω, genotypingCost M n₁ n₂ κ₁ κ₂ c₁ (fun i => X₁ i ω) ∂P) =
      (M : ℝ) * n₁ * κ₁ +
        (∫ ω, ((passingMarkers M c₁ (fun i => X₁ i ω)).card : ℝ) ∂P) * n₂ * κ₂

end WantedExt.Biology.JointAnalysisWanted
