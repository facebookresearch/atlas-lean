/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

namespace WantedExt.Biology.BackgroundCorrectedIntegratedFluorescenceWanted

open MeasureTheory

/-- Integrated object-region readings with the size-adjusted background total subtracted. -/
noncomputable def backgroundCorrectedFluorescence {Pixel : Type*}
    (R B : Finset Pixel) (I : Pixel → ℝ) : ℝ :=
  (∑ i ∈ R, I i) - (R.card : ℝ) / (B.card : ℝ) * ∑ j ∈ B, I j

/-- Background-corrected integrated fluorescence for fixed disjoint nonempty finite regions
`R` and `B`. The estimate subtracts `R.card` background means, is unchanged by a common
additive offset, scales with the linear detector units, and can be negative even when all
readings are nonnegative.

For a linear unsaturated detector, integrable readings satisfy `E[I k] = s k + b k`, with
nonnegative deterministic signal `s` and deterministic background `b`. Integrability encodes
finite expectations and includes the required almost-everywhere measurability. The expected
estimate minus the signal inside `R` is `R.card` times the difference of mean backgrounds,
less the size-adjusted signal in `B`. If no signal enters `B`, the latter term vanishes;
equal mean backgrounds then give an unbiased estimate. The regions do not depend on the
sample, and no independence of pixel noises is assumed. Arithmetic means use `Finset.expect`.

Source: J. C. Waters, “Accuracy and precision in quantitative fluorescence microscopy”,
Journal of Cell Biology (2009), “Background fluorescence reduces dynamic range and decreases
SNR”, equation for object fluorescence, https://doi.org/10.1083/jcb.200903097. -/
public theorem_wanted backgroundCorrectedFluorescence_properties
    {Pixel : Type*} (R B : Finset Pixel)
    (hdisjoint : Disjoint (R : Set Pixel) (B : Set Pixel))
    (hR : R.Nonempty) (hB : B.Nonempty) :
    (∀ J : Pixel → ℝ,
      backgroundCorrectedFluorescence R B J =
        (∑ i ∈ R, J i) - (R.card : ℝ) * B.expect J ∧
      (∀ c : ℝ, backgroundCorrectedFluorescence R B (fun k => J k + c) =
        backgroundCorrectedFluorescence R B J) ∧
      (∀ a : ℝ, backgroundCorrectedFluorescence R B (fun k => a * J k) =
        a * backgroundCorrectedFluorescence R B J)) ∧
    (let J : Bool → ℝ := fun k => if k then 1 else 2
     (∀ k, 0 ≤ J k) ∧ backgroundCorrectedFluorescence {true} {false} J = -1) ∧
    (∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (I : Pixel → Ω → ℝ) (s b : Pixel → ℝ)
        (hs : ∀ k, k ∈ R ∨ k ∈ B → 0 ≤ s k)
        (hI : ∀ k, k ∈ R ∨ k ∈ B → Integrable (I k) μ)
        (hmean : ∀ k, k ∈ R ∨ k ∈ B → (∫ ω, I k ω ∂μ) = s k + b k),
      let F := ∑ i ∈ R, s i
      let estimate := fun ω => backgroundCorrectedFluorescence R B (fun k => I k ω)
      Integrable estimate μ ∧
      (∫ ω, estimate ω ∂μ) - F =
        (R.card : ℝ) * (R.expect b - B.expect b) -
          (R.card : ℝ) / (B.card : ℝ) * ∑ j ∈ B, s j ∧
      ((∀ j ∈ B, s j = 0) →
        (∫ ω, estimate ω ∂μ) - F = (R.card : ℝ) * (R.expect b - B.expect b) ∧
        (R.expect b = B.expect b → (∫ ω, estimate ω ∂μ) = F)))

end WantedExt.Biology.BackgroundCorrectedIntegratedFluorescenceWanted
