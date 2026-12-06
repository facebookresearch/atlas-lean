/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Causality.MisspecifiedExposure

/-! # Expected exposure effects under misspecified exposure mappings -/

@[expose] public section

namespace WantedExt.Biology.ExpectedExposureEffectsWanted

open MeasureTheory MathlibExt.Probability.Causality

/-- **Expected exposure effects under misspecified exposure mappings.**
For a nonempty finite population, let `yr i z` be unit `i`'s potential outcome under
assignment `z`, with design `p` and exposure `e i z` in the finite set `Δ`. The imported
`expectedExposureOutcome e p yr i d` is the design-conditional mean on `{z | e i z = d}`;
`expectedExposureEffect e p yr a b` averages these conditional contrasts over units.
The observed outcome is `yr i z`, so the difference of `exposureHTTotal` values divided
by population size is exactly the Horvitz–Thompson exposure-effect estimator.

If both compared exposures have positive probability for every unit, this estimator is
unbiased, without requiring the mapping to be correctly specified. Under
`ExposureSufficiency e yr`, outcomes agree at any two assignments giving a unit the same
exposure, and the expected effect equals the usual Aronow–Samii exposure-potential contrast.
The countable assignment space with measurable singletons includes the source's finite
binary-assignment model (§4.1). Integrability on the two exposure fibers ensures that the
conditional means exist; it is automatic in that finite model.

Source: F. Sävje, "Causal inference with misspecified exposure mappings: separating definitions
and assumptions", Biometrika (2023), https://doi.org/10.1093/biomet/asad019, Definitions 1–2,
§4.3 and §5.1; unbiasedness via Aronow and Samii (2017), Proposition 8.1, and supplementary
Lemma S4. -/
public theorem_wanted integral_exposureHTTotal_contrast_and_recovery
    {α Ω Δ : Type*} [Fintype α] [Nonempty α] [DecidableEq α] [Finite Δ]
    [DecidableEq Δ] [Countable Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (e : α → Ω → Δ) (p : PMF Ω) (yr : α → Ω → ℝ) (a b : Δ)
    (ha : ∀ i, 0 < exposureProbability e p i a)
    (hb : ∀ i, 0 < exposureProbability e p i b)
    (hya : ∀ i, IntegrableOn (yr i) {z | e i z = a} p.toMeasure)
    (hyb : ∀ i, IntegrableOn (yr i) {z | e i z = b} p.toMeasure) :
    (∫ z, (exposureHTTotal e p yr a z - exposureHTTotal e p yr b z) /
      (Fintype.card α : ℝ) ∂p.toMeasure) = expectedExposureEffect e p yr a b ∧
    (ExposureSufficiency e yr →
      expectedExposureEffect e p yr a b =
        (∑ i, (exposurePotential e yr i a - exposurePotential e yr i b)) /
          (Fintype.card α : ℝ))

end WantedExt.Biology.ExpectedExposureEffectsWanted
