/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.InformationTheory.GaussianDistortionAttainment
public import MathlibExt.InformationTheory.GaussianChannelLogDet

/-!
# Gaussian backward-channel rate-distortion upper bound
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace InformationTheory

open MathlibExt.InformationTheory.GaussianDistortionAttainment
open MathlibExt.InformationTheory.GaussianDistortionFeasibility

/-- For `σ2 > 0` and `0 < D < σ2`, the squared-error rate-distortion function of
`N(0, σ2)` is at most `log (σ2 / D) / (2 * log 2)` bits. Independent real random
variables `Xhat ~ N(0, σ2 - D)` and `Z ~ N(0, D)`, with `X = Xhat + Z`, realize
this bound: `X ~ N(0, σ2)`, the square error is integrable with expectation `D`,
and the joint law of `(X, Xhat)` is distortion feasible with exactly that mutual
information. `HasLaw` supplies almost everywhere measurability; integrability
makes the real expectation a finite-distortion statement.

Source: T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed.,
Wiley, 2006, Chapter 10, Theorem 10.3.2 and its backward-channel construction.
The scalar channel calculation is the gain `1`, input variance `σ2 - D`, noise
variance `D` instance of
`GaussianChannelLogDet.measureMutualInformation_gaussianInput_fin_one`. -/
theorem_wanted gaussianBackwardChannelRateDistortion (σ2 D : ℝ≥0)
    (hσ2 : (0 : ℝ) < (σ2 : ℝ)) (hD : (0 : ℝ) < (D : ℝ))
    (hDσ2 : (D : ℝ) < (σ2 : ℝ)) :
    rateDistortion σ2 (D : ℝ) ≤
        ENNReal.ofReal (Real.log ((σ2 : ℝ) / (D : ℝ)) / (2 * Real.log 2)) ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X Xhat Z : Ω → ℝ) (hXhat : HasLaw Xhat (gaussianReal 0 (σ2 - D)) P)
        (hZ : HasLaw Z (gaussianReal 0 D) P) (hindep : IndepFun Xhat Z P)
        (hX : ∀ ω, X ω = Xhat ω + Z ω),
        let μ := pairLaw P X Xhat ((hXhat.aemeasurable.add hZ.aemeasurable).congr
          (Filter.Eventually.of_forall fun ω => (hX ω).symm)) hXhat.aemeasurable
        HasLaw X (gaussianReal 0 σ2) P ∧
          Integrable (fun ω => (X ω - Xhat ω) ^ 2) P ∧
          (∫ ω, (X ω - Xhat ω) ^ 2 ∂P) = (D : ℝ) ∧
          μ ∈ distortionFeasible σ2 (D : ℝ) ∧
          measureMutualInformation μ =
            ENNReal.ofReal (Real.log ((σ2 : ℝ) / (D : ℝ)) / (2 * Real.log 2))

end InformationTheory
