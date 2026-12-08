/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Bayesian causal inference in multisensory perception -/

@[expose] public section

namespace WantedExt.Biology.MultisensoryCausalInferenceWanted

open MeasureTheory ProbabilityTheory

/-- Law of the source locations, ordered visual then auditory: for `true` (common cause), one
location drawn from the Gaussian with mean `μP` and variance `σP²` and used for both coordinates;
for `false` (separate causes), two independent draws from that Gaussian. The Gaussian argument is
the variance. -/
noncomputable def sourceLaw (common : Bool) (μP σP : ℝ) : Measure (ℝ × ℝ) :=
  let prior := gaussianReal μP (σP ^ 2).toNNReal
  if common then prior.map (fun s => (s, s)) else prior.prod prior

/-- Independent visual and auditory Gaussian measurements conditional on source locations. -/
noncomputable def observationLaw (σV σA : ℝ) (s : ℝ × ℝ) : Measure (ℝ × ℝ) :=
  (gaussianReal s.1 (σV ^ 2).toNNReal).prod (gaussianReal s.2 (σA ^ 2).toNNReal)

/-- Conditional observation density in visual–auditory coordinate order: the product of the Gaussian
density with mean `s.1` and variance `σV²` at `x.1` and the Gaussian density with mean `s.2` and
variance `σA²` at `x.2`. -/
noncomputable def observationDensity (σV σA : ℝ) (s x : ℝ × ℝ) : ℝ :=
  gaussianPDFReal s.1 (σV ^ 2).toNNReal x.1 *
    gaussianPDFReal s.2 (σA ^ 2).toNNReal x.2

/-- Measurement likelihood obtained by integrating out the source locations. -/
noncomputable def likelihood (common : Bool) (μP σV σA σP : ℝ) (x : ℝ × ℝ) : ℝ :=
  ∫ s, observationDensity σV σA s x ∂sourceLaw common μP σP

/-- Prior on the cause and source locations, with common-cause probability `pc`. -/
noncomputable def jointPrior (μP σP pc : ℝ) : Measure (Bool × (ℝ × ℝ)) :=
  ENNReal.ofReal pc • (sourceLaw true μP σP).map (fun s => (true, s)) +
    ENNReal.ofReal (1 - pc) • (sourceLaw false μP σP).map (fun s => (false, s))

/-- Normalized-density posterior for source locations with the cause fixed. -/
noncomputable def sourcePosterior (common : Bool) (μP σV σA σP : ℝ)
    (x : ℝ × ℝ) : Measure (ℝ × ℝ) :=
  (sourceLaw common μP σP).withDensity (fun s =>
    ENNReal.ofReal (observationDensity σV σA s x / likelihood common μP σV σA σP x))

/-- Normalized-density posterior on cause and source locations. Its normalizer
is the observation density integrated against the generative prior. -/
noncomputable def jointPosterior (μP σV σA σP pc : ℝ)
    (x : ℝ × ℝ) : Measure (Bool × (ℝ × ℝ)) :=
  let prior := jointPrior μP σP pc
  let evidence := ∫ z, observationDensity σV σA z.2 x ∂prior
  prior.withDensity (fun z => ENNReal.ofReal (observationDensity σV σA z.2 x / evidence))

/-- Bayesian causal inference for visual and auditory location measurements.
For positive sensory and prior standard deviations and `0 < pc < 1`, the common
source has law `N(μP, σP²)`, whereas separate sources are independent with this law.
Conditional measurements are independent Gaussians with variances `σV²` and `σA²`.
The integrated likelihoods have the stated closed forms; Bayes' rule gives the
common-cause probability, and each posterior mean is the probability-weighted
mixture of the fused and segregated estimates and minimizes posterior squared error.

The posterior is the explicit normalized-density version, so the formulas hold
at every measurement pair, without conditioning on a probability-zero singleton.
Probability normalization and integrability of the posterior means and squared
losses are conclusions, not extra assumptions.

Source: K. P. Körding, U. Beierholm, W. J. Ma, S. Quartz, J. B. Tenenbaum and
L. Shams, "Causal inference in multisensory perception", PLoS ONE 2(9) (2007),
e943, https://doi.org/10.1371/journal.pone.0000943. Results, "Causal Bayesian
inference" and Figure 1; Methods, "Generative model", "Estimating the probability
of a common cause" (Equations 1–6), and "Optimally estimating the position"
(Equations 7–12). Equations 4, 11 and 12 allow the general prior mean `μP`. -/
public theorem_wanted causal_inference_likelihoods_and_estimates
    (μP σV σA σP pc : ℝ) (hσV : 0 < σV) (hσA : 0 < σA) (hσP : 0 < σP)
    (hpc : 0 < pc) (hpc_one : pc < 1) (xV xA : ℝ) :
    let x := (xV, xA)
    let D := σV ^ 2 * σA ^ 2 + σV ^ 2 * σP ^ 2 + σA ^ 2 * σP ^ 2
    let L₁ := likelihood true μP σV σA σP x
    let L₂ := likelihood false μP σV σA σP x
    let P₁ := sourcePosterior true μP σV σA σP x
    let P₂ := sourcePosterior false μP σV σA σP x
    let P := jointPosterior μP σV σA σP pc x
    let q := (P {z | z.1 = true}).toReal
    let fused := (xV / σV ^ 2 + xA / σA ^ 2 + μP / σP ^ 2) /
      (1 / σV ^ 2 + 1 / σA ^ 2 + 1 / σP ^ 2)
    let separateV := (xV / σV ^ 2 + μP / σP ^ 2) / (1 / σV ^ 2 + 1 / σP ^ 2)
    let separateA := (xA / σA ^ 2 + μP / σP ^ 2) / (1 / σA ^ 2 + 1 / σP ^ 2)
    let meanV := ∫ z, z.2.1 ∂P
    let meanA := ∫ z, z.2.2 ∂P
    (∀ s, observationLaw σV σA s =
      volume.withDensity (fun y => ENNReal.ofReal (observationDensity σV σA s y))) ∧
    IsProbabilityMeasure (jointPrior μP σP pc) ∧
    ((jointPrior μP σP pc) {z | z.1 = true}).toReal = pc ∧
    L₁ = 1 / (2 * Real.pi * Real.sqrt D) *
      Real.exp (-((xV - xA) ^ 2 * σP ^ 2 + (xV - μP) ^ 2 * σA ^ 2 +
        (xA - μP) ^ 2 * σV ^ 2) / (2 * D)) ∧
    L₂ = gaussianPDFReal μP (σV ^ 2 + σP ^ 2).toNNReal xV *
      gaussianPDFReal μP (σA ^ 2 + σP ^ 2).toNNReal xA ∧
    0 < L₁ ∧ 0 < L₂ ∧
    q = pc * L₁ / (pc * L₁ + (1 - pc) * L₂) ∧
    IsProbabilityMeasure P₁ ∧ IsProbabilityMeasure P₂ ∧ IsProbabilityMeasure P ∧
    Integrable (fun s => s.1) P₁ ∧ Integrable (fun s => s.2) P₁ ∧
    Integrable (fun s => s.1) P₂ ∧ Integrable (fun s => s.2) P₂ ∧
    (∫ s, s.1 ∂P₁) = fused ∧ (∫ s, s.2 ∂P₁) = fused ∧
    (∫ s, s.1 ∂P₂) = separateV ∧ (∫ s, s.2 ∂P₂) = separateA ∧
    Integrable (fun z => z.2.1) P ∧ Integrable (fun z => z.2.2) P ∧
    meanV = q * fused + (1 - q) * separateV ∧
    meanA = q * fused + (1 - q) * separateA ∧
    (∀ t : ℝ, Integrable (fun z => (z.2.1 - t) ^ 2) P ∧
      Integrable (fun z => (z.2.2 - t) ^ 2) P) ∧
    (∀ t : ℝ, (∫ z, (z.2.1 - meanV) ^ 2 ∂P) ≤ ∫ z, (z.2.1 - t) ^ 2 ∂P) ∧
    (∀ t : ℝ, (∫ z, (z.2.2 - meanA) ^ 2 ∂P) ≤ ∫ z, (z.2.2 - t) ^ 2 ∂P)

end WantedExt.Biology.MultisensoryCausalInferenceWanted
