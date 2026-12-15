/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ShapeConformationalRatio.Estimator
public import Domains.Biology.ShapeConformationalRatio.FinalCert

/-! # Fisher-information bounds for SHAPE conformational ratios -/

@[expose] public section

namespace WantedExt.Biology.ShapeConformationalRatioWanted

open MeasureTheory ProbabilityTheory Filter Topology
open MathlibExt.Probability.Statistics.FisherInformation

/-- Fisher-information limit for estimating a conformational ratio from independent SHAPE
reactivities at positions with different pairing statuses. A single observation is the
weighted sum of independent unpaired and center-paired variables, whose empirical laws are
exponential (rate 1.46797) and GEV (shape 0.762581, scale 0.0492536, location 0.0395857).
With `k` positions unpaired in structure A and `ℓ` in structure B, information is
`k * I(p) + ℓ * I(1-p)`. Local unbiasedness, finite second moment and differentiation under
the integral sign are made explicit in `RegularEstimator`; the Cramér–Rao prerequisite is
already proved, as used by `cramerRao_sample`.

The numerical report `I(1/2) ≈ 2.15` is expressed as an enclosure of radius 0.005
(rounding to two decimal places), not an exact identity. The enclosure is proved by a
certified interval computation. The exact equal-mixture bound is `1 / (n * I(1/2))`; the
enclosure gives the conservative constant 2.155. The source's literal `1 / (2.15 * n)` bound is
included under the additional one-sided certificate `I(1/2) ≤ 2.15`, which the rounded report
alone does not imply. The general bound with `max I(p) I(1-p)` records inverse-linear scaling
in the number `n = k + ℓ` of differing positions, with the conformational ratio fixed.

Source: T. Greenwood and C. E. Heitsch, "Deconvolving RNA Base Pairing Signals",
Section 5, equation (7), Lemma 4, and Introduction, Conclusion 2,
https://doi.org/10.48550/arXiv.1801.03055. -/
public theorem shape_conformational_ratio_information_bound :
    (∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X₁ X₂ : Ω → ℝ) (p : ℝ), p ∈ Set.Ioo (0 : ℝ) 1 →
      HasLaw X₁ (lawOf volume (fun _ : ℝ => unpairedDensity) 0) P →
      HasLaw X₂ (lawOf volume (fun _ : ℝ => pairedDensity) 0) P →
      IndepFun X₁ X₂ P →
      HasLaw (fun ω => p * X₁ ω + (1 - p) * X₂ ω)
        (lawOf volume shapeDensity p) P) ∧
    (∀ p : ℝ, p ∈ Set.Ioo (0 : ℝ) 1 →
      information p = ∫ x : ℝ,
        deriv (fun q => Real.log (shapeDensity q x)) p ^ 2 * shapeDensity p x) ∧
    |information (1 / 2) - 2.15| ≤ 0.005 ∧
    (∀ (k ℓ : ℕ) (p : ℝ), p ∈ Set.Ioo (0 : ℝ) 1 →
      fisherInformation (sampleReference k ℓ) (sampleDensity k ℓ) p =
        (k : ℝ) * information p + (ℓ : ℝ) * information (1 - p)) ∧
    (∀ (k ℓ : ℕ) (p : ℝ) (T : Sample k ℓ → ℝ),
      0 < k + ℓ → p ∈ Set.Ioo (0 : ℝ) 1 → RegularEstimator k ℓ p T →
      let V := variance T (lawOf (sampleReference k ℓ) (sampleDensity k ℓ) p)
      V = (∫ x, (T x - p) ^ 2 * sampleDensity k ℓ p x ∂sampleReference k ℓ) ∧
      1 / ((k : ℝ) * information p + (ℓ : ℝ) * information (1 - p)) ≤ V ∧
      1 / ((k + ℓ : ℕ) * max (information p) (information (1 - p))) ≤ V ∧
      (p = 1 / 2 →
        1 / ((k + ℓ : ℕ) * information (1 / 2)) ≤ V ∧
        1 / (2.155 * (k + ℓ : ℕ)) ≤ V ∧
        (information (1 / 2) ≤ 2.15 → 1 / (2.15 * (k + ℓ : ℕ)) ≤ V))) := by
  have hb := Domains.Biology.ShapeConformationalRatio.Num.information_half_bounds
  refine ⟨fun Ω _ P _ X₁ X₂ p hp h₁ h₂ hi => Domains.Biology.ShapeConformationalRatio.shape_hasLaw
      hp h₁ h₂ hi,
    fun p _ => Domains.Biology.ShapeConformationalRatio.information_eq p, ?_, fun k ℓ p hp =>
        Domains.Biology.ShapeConformationalRatio.fisherInformation_sample hp,
    fun k ℓ p T _ hp hreg => Domains.Biology.ShapeConformationalRatio.estimator_bounds hp hreg hb.2⟩
  rw [abs_le]
  constructor <;> linarith [hb.1, hb.2]

end WantedExt.Biology.ShapeConformationalRatioWanted
