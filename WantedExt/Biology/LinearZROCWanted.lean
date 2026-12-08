/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.BerryEsseenModel
public import Mathlib.Logic.Function.Basic

/-! # Linear zROC of the Gaussian recognition-memory model -/

@[expose] public section

namespace WantedExt.Biology.LinearZROCWanted

open ProbabilityTheory

/-- Probability that a new item's standard normal strength exceeds criterion `c`. -/
noncomputable def falseAlarmRate (c : ℝ) : ℝ :=
  (gaussianReal 0 1).real (Set.Ioi c)

/-- Probability that an old item's strength exceeds `c`; `σ` is its standard deviation
when `σ > 0`, and the Gaussian variance parameter is `σ²`. -/
noncomputable def hitRate (μ σ c : ℝ) : ℝ :=
  (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩).real (Set.Ioi c)

/-- Inverse of `BerryEsseenModel.normalCDF` on `(0,1)`; values elsewhere are unspecified. -/
noncomputable def normalScore (p : ℝ) : ℝ :=
  Function.invFun BerryEsseenModel.normalCDF p

/-- In the Gaussian recognition-memory model with new-item law `N(0,1)` and old-item law
`N(μ,σ²)`, every real criterion gives false-alarm and hit probabilities strictly between
zero and one, with normal scores `-c` and `(μ-c)/σ`. The zROC is the entire straight line
with slope `1/σ` and intercept `μ/σ`, and each point corresponds to exactly one criterion.
Real parameters and criteria express finiteness; `σ > 0` allows equal variances as well.

Sources: H. Stanislaw and N. Todorov, "Calculation of signal detection theory measures",
Behavior Research Methods, Instruments, & Computers 31 (1999), pp. 141–143,
https://doi.org/10.3758/BF03207704; J. J. Starns et al., "Evaluating the unequal-variance
and dual-process explanations of zROC slopes with response time data and the diffusion
model", Cognitive Psychology (2012), "Accuracy Models and ROCs", Fig. 1,
https://pmc.ncbi.nlm.nih.gov/articles/PMC3257827/. -/
public theorem_wanted linear_zROC (μ σ : ℝ) (hσ : 0 < σ) :
    (∀ c : ℝ,
      falseAlarmRate c = 1 - BerryEsseenModel.normalCDF c ∧
      falseAlarmRate c = BerryEsseenModel.normalCDF (-c) ∧
      hitRate μ σ c = BerryEsseenModel.normalCDF ((μ - c) / σ) ∧
      falseAlarmRate c ∈ Set.Ioo 0 1 ∧
      hitRate μ σ c ∈ Set.Ioo 0 1 ∧
      normalScore (falseAlarmRate c) = -c ∧
      normalScore (hitRate μ σ c) = (μ - c) / σ ∧
      normalScore (hitRate μ σ c) = μ / σ + normalScore (falseAlarmRate c) / σ) ∧
    Function.Bijective (fun c : ℝ => normalScore (falseAlarmRate c)) ∧
    (∀ x y : ℝ,
      y = μ / σ + x / σ ↔
        ∃! c : ℝ, normalScore (falseAlarmRate c) = x ∧ normalScore (hitRate μ σ c) = y)

end WantedExt.Biology.LinearZROCWanted
