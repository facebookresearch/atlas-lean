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
public import Domains.Biology.StatisticalGenetics.JointAnalysis

@[expose] public noncomputable section

namespace WantedExt.Biology.JointAnalysisWanted

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

/-- The joint thresholds `c₂ ≥ 0` with `P(|Z₁| > c₁, |Z| > c₂) = α` when `(Z₁, Z)` is bivariate
standard normal with correlation `√π`. The set may be empty for an infeasible target. -/
def calibratedThresholds (π c₁ α : ℝ) : Set ℝ :=
  {c₂ | 0 ≤ c₂ ∧ (jointNullLaw π).real (rejectionRegion c₁ c₂) = α}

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

end WantedExt.Biology.JointAnalysisWanted
