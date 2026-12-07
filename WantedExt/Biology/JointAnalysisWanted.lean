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

/-- The joint statistic `√π z₁ + √(1 − π) z₂` of the stage statistics `z₁`, `z₂` when stage 1
carries the fraction `π` of the information. -/
def jointStatistic (π z₁ z₂ : ℝ) : ℝ :=
  Real.sqrt π * z₁ + Real.sqrt (1 - π) * z₂

/-- Bivariate standard normal law of the first-stage and joint statistics under the null,
with correlation `√π`, for `0 < π < 1`. -/
abbrev jointNullLaw (π : ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  multivariateGaussian 0 (Matrix.of fun i j : Fin 2 => if i = j then 1 else Real.sqrt π)

/-- The rejection region: the pairs `(z₁, z)` of a first-stage statistic and a joint statistic
with `|z₁| > c₁` and `|z| > c₂`. A marker is significant when it passes both the first-stage
threshold `c₁` and the joint threshold `c₂`. -/
def rejectionRegion (c₁ c₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | c₁ < |z 0| ∧ c₂ < |z 1|}

/-- The joint thresholds `c₂ ≥ 0` with `P(|Z₁| > c₁, |Z| > c₂) = α` when `(Z₁, Z)` is bivariate
standard normal with correlation `√π`. The set may be empty for an infeasible target. -/
def calibratedThresholds (π c₁ α : ℝ) : Set ℝ :=
  {c₂ | 0 ≤ c₂ ∧ (jointNullLaw π).real (rejectionRegion c₁ c₂) = α}

/-- The markers `i` among `M` whose first-stage statistic passes the gate `|z₁ᵢ| > c₁`; exactly
these are genotyped in stage two. -/
def passingMarkers (M : ℕ) (c₁ : ℝ) (z₁ : Fin M → ℝ) : Finset (Fin M) :=
  Finset.univ.filter fun i => c₁ < |z₁ i|

/-- The realized genotyping cost `M n₁ κ₁ + #{i : |z₁ᵢ| > c₁} n₂ κ₂` for stage sizes `n₁`, `n₂`
and per-genotype costs `κ₁`, `κ₂`: all `M` markers are genotyped on the stage-one sample, and the
markers passing the first-stage gate on the stage-two sample. -/
def genotypingCost (M : ℕ) (n₁ n₂ κ₁ κ₂ c₁ : ℝ) (z₁ : Fin M → ℝ) : ℝ :=
  M * n₁ * κ₁ + (passingMarkers M c₁ z₁).card * n₂ * κ₂

/-- A design `(p, q, c₁, c₂)`: the fractions `p` of cases and `q` of controls genotyped in
stage one, the first-stage threshold `c₁` and the joint threshold `c₂`. Equal allocation is
`p = q = π`. -/
abbrev Design := Fin 4 → ℝ

/-- The designs `(p, q, c₁, c₂)` of a given set with `0 < p < 1`, `0 < q < 1`, `c₁ ≥ 0`, `c₂ ≥ 0`
and null rejection probability `α`: the rejection region for `c₁`, `c₂` has probability `α` under
the bivariate standard normal law with correlation `√p` when `p = q`, and under a given joint null
law of the design otherwise. Stanhope and Skol (2012), PLoS ONE 7, e42367, set the problem up under
their allele-frequency model; their design parameters are "the respective proportions of cases and
controls allocated to stage 1" and "the expected proportion of markers selected for follow-up in
stage 2 if no markers are associated with disease" (Methods). -/
def feasibleDesigns (designs : Set Design) (α : ℝ)
    (nullLaw : Design → ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) : Set Design :=
  {d | d ∈ designs ∧ 0 < d 0 ∧ d 0 < 1 ∧ 0 < d 1 ∧ d 1 < 1 ∧ 0 ≤ d 2 ∧ 0 ≤ d 3 ∧
    (if d 0 = d 1 then jointNullLaw (d 0) else (nullLaw d).toMeasure).real
      (rejectionRegion (d 2) (d 3)) = α}

/-- The power of a design `(p, q, c₁, c₂)`: the probability of the rejection region for `c₁`, `c₂`
under a given alternative joint law of the design, so that a marker must pass both gates. The
alternative law is arbitrary here. Stanhope and Skol (2012), PLoS ONE 7, e42367, set the problem
up under their allele-frequency model, with design parameters "the respective proportions of cases
and controls allocated to stage 1" and "the expected proportion of markers selected for follow-up in
stage 2 if no markers are associated with disease" (Methods). -/
def designPower
    (alternativeLaw : Design → ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)))
    (d : Design) : ℝ :=
  (alternativeLaw d).toMeasure.real (rejectionRegion (d 2) (d 3))

/-- The expected genotyping cost of a design `(p, q, c₁, c₂)`: the expectation of
`M n₁ κ₁ + #{i : |z₁ᵢ| > c₁} n₂ κ₂` under a given stage-one law of the first-stage statistics `z₁`
of all `M` markers, with stage sizes `n₁ = N_cases p + N_controls q` and
`n₂ = N_cases (1 − p) + N_controls (1 − q)`. The stage-one law covers associated markers too and
need not make markers independent, and the stage sizes are real numbers, integer sizes being a
special case. Stanhope and Skol (2012), PLoS ONE 7, e42367, set the problem up under their
allele-frequency model, with design parameters "the respective proportions of cases and controls
allocated to stage 1" and "the expected proportion of markers selected for follow-up in stage 2 if
no markers are associated with disease" (Methods). -/
def designCost (M Ncases Ncontrols : ℕ) (κ₁ κ₂ : ℝ≥0)
    (stageOneLaw : Design → ProbabilityMeasure (Fin M → ℝ)) (d : Design) : ℝ :=
  ∫ z₁, genotypingCost M (Ncases * d 0 + Ncontrols * d 1)
    (Ncases * (1 - d 0) + Ncontrols * (1 - d 1)) κ₁ κ₂ (d 2) z₁
    ∂(stageOneLaw d).toMeasure

/-- The feasible designs with power at least a required level whose expected cost is least among all
such designs. Such a design need not exist. Stanhope and Skol (2012), PLoS ONE 7, e42367, pose this
problem as "minimum cost, power constrained designs for the unrestricted 2S-GWAS" (Introduction),
under their allele-frequency model. -/
def minimumCostDesigns (M Ncases Ncontrols : ℕ) (κ₁ κ₂ : ℝ≥0)
    (designs : Set Design) (α powerRequired : ℝ)
    (nullLaw alternativeLaw : Design → ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)))
    (stageOneLaw : Design → ProbabilityMeasure (Fin M → ℝ)) : Set Design :=
  {d | d ∈ feasibleDesigns designs α nullLaw ∧ powerRequired ≤ designPower alternativeLaw d ∧
    IsMinOn (designCost M Ncases Ncontrols κ₁ κ₂ stageOneLaw)
      {e | e ∈ feasibleDesigns designs α nullLaw ∧ powerRequired ≤ designPower alternativeLaw e} d}

/-- The feasible designs with expected cost within a budget whose power is greatest among all such
designs. Such a design need not exist. Stanhope and Skol (2012), PLoS ONE 7, e42367, pose this
problem as "2S-GWAS designs that maximize power with respect to a cost constraint" (Introduction),
under their allele-frequency model. -/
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
`P(|Z₁| > c₁, |Zjoint| > c₂)` under that law. Not stated here: for a target `α` (for example
`0.05 / M`) the joint threshold solves this equation, as in `calibratedThresholds π c₁ α`.

The expected cost is `M n₁ κ₁ + E[number passing stage one] n₂ κ₂`. Measurability is explicit,
and `X₁` contains the first-stage statistics of all markers, including associated markers;
there is no independence assumption between markers. Not stated here: the design problems
of minimum cost at a required power and maximum power within a budget, over equal or separate
stage-one fractions of cases and controls, which `minimumCostDesigns` and `maximumPowerDesigns`
define.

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
