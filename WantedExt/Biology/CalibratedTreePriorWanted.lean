/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-! # Conditional construction of a calibrated tree prior -/

@[expose] public section

namespace WantedExt.Biology.CalibratedTreePriorWanted

open MeasureTheory
open scoped ENNReal NNReal

/-- Let `G` be the measurable space of ranked time trees on a fixed set of taxa, optionally
restricted to trees in which the calibrated taxon set is monophyletic, and let `τ` give its
most recent common ancestor's age. For a tree prior `fG` with age marginal `fT` and a desired
calibration density `ρT`, the conditional construction
`ρG g = fG g * (ρT (τ g) / fT (τ g))` is normalized and has age marginal `ρT`.
Trees of equal calibrated age retain their relative weights: the cross-product identity
holds on every age fiber, and the ratio identity holds wherever its denominators are nonzero.

The reference measure `μ` on trees is sigma-finite, and the densities are finite nonnegative
representatives. The age map and densities are measurable,
the original prior and calibration integrate to one, and the calibration is supported where
the original age density is nonzero, up to Lebesgue-null sets. These regularity and support
conditions make the density construction well defined as a probability law. Division is
totalized at zero; the marginal identity is equality of pushforward measures, expressing
equality of marginal densities almost everywhere rather than singleton probabilities.

Source: J. Heled and A. J. Drummond, "Calibrated tree priors for relaxed phylogenetics and
divergence time estimation", Systematic Biology 61(1) (2012), 138–149, Equations 1–5,
section "Constructing a Tree Prior with an Arbitrary Marginal Distribution on the Time of an
Internal Node", https://doi.org/10.1093/sysbio/syr087. -/
public theorem_wanted conditionalTreePrior (G : Type*) [MeasurableSpace G]
    (μ : Measure G) [SigmaFinite μ] (τ : G → ℝ) (fG : G → ℝ≥0)
    (fT ρT : ℝ → ℝ≥0) (hτ : Measurable τ) (hτ_nonneg : ∀ g, 0 ≤ τ g)
    (hfG : Measurable fG) (hfT : Measurable fT) (hρT : Measurable ρT)
    (hprior : ∫⁻ g, (fG g : ℝ≥0∞) ∂μ = 1)
    (hmarginal : Measure.map τ (μ.withDensity (fun g => (fG g : ℝ≥0∞))) =
      volume.withDensity (fun x => (fT x : ℝ≥0∞)))
    (hcalibration : ∫⁻ x, (ρT x : ℝ≥0∞) = 1)
    (hsupport : ∀ᵐ x ∂(volume : Measure ℝ), ρT x ≠ 0 → fT x ≠ 0) :
    let ρG : G → ℝ≥0 := fun g => fG g * (ρT (τ g) / fT (τ g))
    (∫⁻ g, (ρG g : ℝ≥0∞) ∂μ = 1) ∧
      Measure.map τ (μ.withDensity (fun g => (ρG g : ℝ≥0∞))) =
        volume.withDensity (fun x => (ρT x : ℝ≥0∞)) ∧
      ∀ g₁ g₂ : G, τ g₁ = τ g₂ →
        ρG g₁ * fG g₂ = fG g₁ * ρG g₂ ∧
          (fG g₂ ≠ 0 → ρT (τ g₂) ≠ 0 → fT (τ g₂) ≠ 0 →
            ρG g₁ / ρG g₂ = fG g₁ / fG g₂)

end WantedExt.Biology.CalibratedTreePriorWanted
