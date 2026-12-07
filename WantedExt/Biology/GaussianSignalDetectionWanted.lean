/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Logic.Function.Basic
public import MathlibExt.Probability.BerryEsseenModel

/-! # Sensitivity and response bias in Gaussian yes/no detection -/

@[expose] public section

namespace WantedExt.Biology.GaussianSignalDetectionWanted

open ProbabilityTheory

/-- The standard normal inverse CDF, used only for probabilities in `(0, 1)`. -/
noncomputable def normalQuantile (p : ℝ) : ℝ :=
  Function.invFun BerryEsseenModel.normalCDF p

/-- Probability of responding yes (`X > k`) under the signal law `N(d, 1)`. -/
noncomputable def hitRate (d k : ℝ) : ℝ :=
  (gaussianReal d 1).real (Set.Ioi k)

/-- Probability of responding yes (`X > k`) under the noise law `N(0, 1)`. -/
noncomputable def falseAlarmRate (k : ℝ) : ℝ :=
  (gaussianReal 0 1).real (Set.Ioi k)

/-- Criterion location relative to the midpoint of the two Gaussian means. -/
noncomputable def criterionLocation (d k : ℝ) : ℝ := k - d / 2

/-- Signal-to-noise density ratio at the response criterion. -/
noncomputable def likelihoodRatio (d k : ℝ) : ℝ :=
  gaussianPDFReal 0 1 (k - d) / gaussianPDFReal 0 1 k

/-- In the equal-variance Gaussian yes/no model with arbitrary real sensitivity `d` and
criterion `k`, the actual hit and false-alarm probabilities are `Φ(d - k)` and `Φ(-k)`.
Every pair of interior rates uniquely determines both parameters. Their normal quantiles
recover sensitivity and criterion location, and the logarithmic density ratio equals both
`c * d` and half the difference of squared quantiles. With sensitivity fixed, the quantiles
lie on a line of slope one: changing the criterion preserves recovered sensitivity and
changes criterion location by exactly the criterion displacement. Inverse-CDF recovery
applies only to rates strictly between zero and one.

Source: H. Stanislaw and N. Todorov, "Calculation of signal detection theory measures",
Behavior Research Methods, Instruments, & Computers 31(1) (1999), 137–149, equal-variance
model p. 138, Equation 1, Equations 5–6 and criterion formula pp. 141–142, and z-space ROC
slope p. 143, https://pubmed.ncbi.nlm.nih.gov/10495845/. -/
public theorem_wanted sensitivity_responseBias :
    (∀ d k : ℝ,
      let H := hitRate d k
      let F := falseAlarmRate k
      H = BerryEsseenModel.normalCDF (d - k) ∧
      F = BerryEsseenModel.normalCDF (-k) ∧
      H ∈ Set.Ioo 0 1 ∧ F ∈ Set.Ioo 0 1 ∧
      d = normalQuantile H - normalQuantile F ∧
      criterionLocation d k = -(normalQuantile H + normalQuantile F) / 2 ∧
      0 < likelihoodRatio d k ∧
      Real.log (likelihoodRatio d k) = criterionLocation d k * d ∧
      Real.log (likelihoodRatio d k) = (normalQuantile F ^ 2 - normalQuantile H ^ 2) / 2 ∧
      normalQuantile H = normalQuantile F + d) ∧
    (∀ H F : ℝ, H ∈ Set.Ioo 0 1 → F ∈ Set.Ioo 0 1 →
      ∃! p : ℝ × ℝ, hitRate p.1 p.2 = H ∧ falseAlarmRate p.2 = F) ∧
    (∀ d k₁ k₂ : ℝ,
      normalQuantile (hitRate d k₁) - normalQuantile (falseAlarmRate k₁) =
        normalQuantile (hitRate d k₂) - normalQuantile (falseAlarmRate k₂) ∧
      criterionLocation d k₂ - criterionLocation d k₁ = k₂ - k₁ ∧
      (criterionLocation d k₁ = criterionLocation d k₂ ↔ k₁ = k₂))

end WantedExt.Biology.GaussianSignalDetectionWanted
