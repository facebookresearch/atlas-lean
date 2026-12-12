/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.QuantileContrast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The quantile-integrated variance effect of a variant

The input is the phenotype law at each genotype dosage, with other covariates held fixed.
In a linear quantile model, subtracting the quantile at dosage zero from that at dosage one
identifies its slope. QUAIL integrates the upper-minus-lower differences of these slopes.
This is a signed spread effect, not a difference of second moments. A nonzero value is a
signal for a variance quantitative trait locus; a zero value need not exclude every change
in distribution. Westerman et al., STAR Methods, “Genome-wide models,” subsection iii,
display the intercept-free equation `Q(t | g) = g β(t)` for the variance scan. Their
mean-centering of BMI pertains to the interaction scan in subsection ii. At fixed covariates,
Miao et al.'s model allows an intercept. The location and scale calculations are derived here.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace StatisticalGenetics

/-- For phenotype laws `P g` at dosage `g`, the unit-dosage quantile slope profile is
`Q₁(t) - Q₀(t)` at each interior quantile level `t`. It gives the coefficient of dosage
in an affine conditional quantile regression at fixed covariates. Outside `(0,1)` both
quantiles, hence their difference, are zero by convention.

Sources: J. Miao et al., Methods, doi:10.1073/pnas.2212959119; K. E. Westerman et al.,
STAR Methods, “Genome-wide models,” iii (intercept-free vGWAS equation),
doi:10.1016/j.xgen.2025.101075. -/
noncomputable def variantQuantileSlope (P : ℝ → ProbabilityMeasure ℝ) (t : ℝ) : ℝ :=
  cdfQuantile (P 1) t - cdfQuantile (P 0) t

/-- At one fixed level `t ∈ (0,1)`, if the quantiles of the phenotype laws `P 0` and `P 1`
are `α` and `α + β`, respectively, the unit-dosage slope at `t` is `β`.

Sources: J. Miao et al., Methods, conditional quantile regression,
doi:10.1073/pnas.2212959119; identification by subtraction is derived here. -/
theorem variantQuantileSlope_of_affine (P : ℝ → ProbabilityMeasure ℝ) {α β : ℝ}
    {t : Ioo (0 : ℝ) 1} (h₀ : cdfQuantile (P 0) t = α) (h₁ : cdfQuantile (P 1) t = α + β) :
    variantQuantileSlope P t = β := by
  rw [variantQuantileSlope, h₁, h₀]
  ring

/-- The quantile-integrated variance effect of a variant with conditional phenotype laws `P`
is the integral from zero to one half of `β(1 - t) - β(t)`, where `β = Q₁ - Q₀` is its
unit-dosage quantile slope. The integral is Lebesgue; if the gap is not integrable, the
real-valued integral is zero by convention, not an estimate of zero spread change.

Sources: K. E. Westerman et al., STAR Methods, “Variance effects: genome-wide variance study
(vGWAS)”, doi:10.1016/j.xgen.2025.101075; J. Miao et al., doi:10.1073/pnas.2212959119. -/
noncomputable def quantileIntegratedVarianceEffect (P : ℝ → ProbabilityMeasure ℝ) : ℝ :=
  pairedQuantileIntegral (variantQuantileSlope P)

/-- The weighted effect for phenotype laws `P` and real quantile weights `w` integrates
`w(t) * β(t)` over the unit interval, where `β` is the unit-dosage quantile slope. For a
nonintegrable product the real-valued integral is zero by convention.

Sources: J. Miao et al., Methods, “Step 2: Estimate the quantile integral effect”,
doi:10.1073/pnas.2212959119. -/
noncomputable def weightedVarianceEffect (P : ℝ → ProbabilityMeasure ℝ) (w : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, w t * variantQuantileSlope P t

/-- When the unit-dosage quantile slope for `P` is integrable on `(0,1)`, using weight `-1`
below one half and `1` at or above one half gives the quantile-integrated variance effect.

Sources: J. Miao et al., Methods, “Step 2: Estimate the quantile integral effect”,
doi:10.1073/pnas.2212959119. -/
theorem quantileIntegratedVarianceEffect_eq_weighted (P : ℝ → ProbabilityMeasure ℝ)
    (hi : IntervalIntegrable (variantQuantileSlope P) volume 0 1) :
    quantileIntegratedVarianceEffect P = weightedVarianceEffect P
      (fun t ↦ if t < 1 / 2 then -1 else 1) :=
  pairedQuantileIntegral_eq_signed hi

/-- Replacing every phenotype by `a + b * Y`, with any real offset `a` and positive scale
`b`, multiplies the quantile-integrated variance effect of the dosage laws `P` by `b`.
In particular a change of origin (`b = 1`) leaves the effect unchanged.

Sources: derived here from the definition in Westerman et al., STAR Methods,
doi:10.1016/j.xgen.2025.101075. -/
theorem quantileIntegratedVarianceEffect_map_posAffine (P : ℝ → ProbabilityMeasure ℝ)
    (a : ℝ) {b : ℝ} (hb : 0 < b) :
    quantileIntegratedVarianceEffect (fun g ↦ (P g).map (fun x ↦ a + b * x)) =
      b * quantileIntegratedVarianceEffect P := by
  unfold quantileIntegratedVarianceEffect
  rw [← pairedQuantileIntegral_affine 0 b]
  apply pairedQuantileIntegral_congr
  intro t ht
  simp only [variantQuantileSlope, cdfQuantile_map_posAffine _ _ hb ht]
  ring

/-- For residual probability law `ν`, the conditional trait law at dosage `g` is the image
of `ν` by `x ↦ μ + g * b + (1 + g * κ) * x`, with real location `μ`, dosage location slope
`b`, and dosage scale slope `κ`. The positive-scale quantile formulas require `1 + g * κ > 0`.

Sources: location-scale model analyzed here using the QUAIL definition of Westerman et al.,
STAR Methods, doi:10.1016/j.xgen.2025.101075. -/
noncomputable def locationScaleTraitLaw (ν : ProbabilityMeasure ℝ) (μ b κ g : ℝ) :
    ProbabilityMeasure ℝ :=
  ν.map (fun x ↦ μ + g * b + (1 + g * κ) * x)

/-- For residual law `ν` of quantile `q`, at level `0 < t < 1` and dosage `g` with
`1 + g * κ > 0`, the location-scale trait quantile has intercept `μ + q(t)` and dosage
coefficient `b + κ * q(t)`. Taking `b = 0` gives the pure scale-shift model.

Sources: derived here from positive affine quantile transport and the linear quantile model
in Miao et al., Methods, doi:10.1073/pnas.2212959119. -/
theorem cdfQuantile_locationScaleTraitLaw (ν : ProbabilityMeasure ℝ) (μ b κ g : ℝ)
    {t : ℝ} (ht : t ∈ Ioo 0 1) (hg : 0 < 1 + g * κ) :
    cdfQuantile (locationScaleTraitLaw ν μ b κ g) t =
      (μ + cdfQuantile ν t) + g * (b + κ * cdfQuantile ν t) := by
  rw [locationScaleTraitLaw, cdfQuantile_map_posAffine _ _ hg ht]
  ring

/-- At an interior level `t`, if scale at dosage one is positive (`1 + κ > 0`), the
unit-dosage slope of the location-scale trait with residual law `ν` is `b + κ * Qν(t)`,
independently of its baseline location `μ`.

Sources: derived here from the quantile slope in Miao et al., Methods,
doi:10.1073/pnas.2212959119. -/
theorem variantQuantileSlope_locationScale (ν : ProbabilityMeasure ℝ) (μ b κ : ℝ)
    {t : ℝ} (ht : t ∈ Ioo 0 1) (hκ : 0 < 1 + κ) :
    variantQuantileSlope (locationScaleTraitLaw ν μ b κ) t = b + κ * cdfQuantile ν t := by
  rw [variantQuantileSlope, cdfQuantile_locationScaleTraitLaw _ _ _ _ 1 ht (by simpa using hκ),
    cdfQuantile_locationScaleTraitLaw _ _ _ _ 0 ht (by simp)]
  ring

/-- In the location-scale trait with residual law `ν`, any location parameters `μ,b` and
positive scale at dosage one (`1 + κ > 0`), the integrated variance effect is exactly `κ`
times the integral of `Qν(1-t) - Qν(t)` from zero to one half.

Sources: derived here from the paired integral in Westerman et al., STAR Methods,
doi:10.1016/j.xgen.2025.101075. -/
theorem quantileIntegratedVarianceEffect_locationScale (ν : ProbabilityMeasure ℝ) (μ b κ : ℝ)
    (hκ : 0 < 1 + κ) :
    quantileIntegratedVarianceEffect (locationScaleTraitLaw ν μ b κ) =
      κ * pairedQuantileIntegral (cdfQuantile ν) := by
  unfold quantileIntegratedVarianceEffect
  rw [← pairedQuantileIntegral_affine b κ]
  exact pairedQuantileIntegral_congr fun _ ht ↦ variantQuantileSlope_locationScale ν μ b κ ht hκ

/-- If dosage changes only the location, i.e. `Y = μ + g * b + ε` for a common residual
probability law `ν`, the quantile-integrated variance effect vanishes for every `μ,b`.

Sources: derived here from Westerman et al., STAR Methods, doi:10.1016/j.xgen.2025.101075. -/
theorem quantileIntegratedVarianceEffect_location (ν : ProbabilityMeasure ℝ) (μ b : ℝ) :
    quantileIntegratedVarianceEffect (locationScaleTraitLaw ν μ b 0) = 0 := by
  rw [quantileIntegratedVarianceEffect_locationScale _ _ _ _ (by norm_num), zero_mul]

/-- For any residual probability law and any location parameters `μ,b`, a nonnegative
scale slope `κ` gives a nonnegative integrated variance effect, since quantiles are monotone.

Sources: derived here from the upper-minus-lower integral of Westerman et al.,
doi:10.1016/j.xgen.2025.101075. -/
theorem quantileIntegratedVarianceEffect_locationScale_nonneg (ν : ProbabilityMeasure ℝ)
    (μ b : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
    0 ≤ quantileIntegratedVarianceEffect (locationScaleTraitLaw ν μ b κ) := by
  rw [quantileIntegratedVarianceEffect_locationScale _ _ _ _ (by linarith)]
  exact mul_nonneg hκ (pairedQuantileIntegral_nonneg (cdfQuantile_monoOn ν))

/-- For fixed residual law `ν` and locations `μ,b`, if `Qν` is strictly increasing on `(0,1)`
and its paired gap is integrable on `(0,1/2)`, the effect is strictly increasing in `κ` on
`(-1,∞)`, where the scale at both comparison dosages is positive.

Sources: derived here from the upper-minus-lower integral of Westerman et al.,
doi:10.1016/j.xgen.2025.101075. -/
theorem strictMonoOn_quantileIntegratedVarianceEffect_scale (ν : ProbabilityMeasure ℝ) (μ b : ℝ)
    (hs : StrictMonoOn (cdfQuantile ν) (Ioo 0 1))
    (hi : IntervalIntegrable (fun t ↦ cdfQuantile ν (1 - t) - cdfQuantile ν t) volume 0 (1 / 2)) :
    StrictMonoOn (fun κ ↦ quantileIntegratedVarianceEffect (locationScaleTraitLaw ν μ b κ))
      (Ioi (-1)) := by
  intro x hx y hy hxy
  change -1 < x at hx
  change -1 < y at hy
  change quantileIntegratedVarianceEffect (locationScaleTraitLaw ν μ b x) <
    quantileIntegratedVarianceEffect (locationScaleTraitLaw ν μ b y)
  rw [quantileIntegratedVarianceEffect_locationScale _ _ _ _ (by linarith : 0 < 1 + x),
    quantileIntegratedVarianceEffect_locationScale _ _ _ _ (by linarith : 0 < 1 + y)]
  exact mul_lt_mul_of_pos_right hxy (pairedQuantileIntegral_pos hs hi)

/-- For strictly positive scale slope `κ`, a residual quantile strictly increasing on `(0,1)`
with integrable paired gap on `(0,1/2)` gives strictly positive integrated variance effect
for any location parameters `μ,b`.

Sources: derived here from the paired integral of Westerman et al.,
doi:10.1016/j.xgen.2025.101075. -/
theorem quantileIntegratedVarianceEffect_locationScale_pos (ν : ProbabilityMeasure ℝ) (μ b : ℝ)
    {κ : ℝ} (hκ : 0 < κ) (hs : StrictMonoOn (cdfQuantile ν) (Ioo 0 1))
    (hi : IntervalIntegrable (fun t ↦ cdfQuantile ν (1 - t) - cdfQuantile ν t) volume 0 (1 / 2)) :
    0 < quantileIntegratedVarianceEffect (locationScaleTraitLaw ν μ b κ) := by
  rw [quantileIntegratedVarianceEffect_locationScale _ _ _ _ (by linarith)]
  exact mul_pos hκ (pairedQuantileIntegral_pos hs hi)

/-- For positive scale slope `κ`, any locations `μ,b`, and residual probability law `ν` with
finite first absolute moment and strictly increasing quantile on `(0,1)`, the integrated
variance effect is positive. The finite moment implies the paired quantile gap is integrable.
Without it that gap can diverge: the standard Cauchy gap is `2 cot(π t)`, asymptotic to
`2/(π t)` at zero. A nonintegrable gap has real-valued Lebesgue integral zero by convention.

Sources: derived here from the inverse-transform identity `map_cdfQuantile_restrict_Icc`
and the QUAIL definition in Westerman et al., “Genome-wide models,” subsection iii,
doi:10.1016/j.xgen.2025.101075. -/
theorem quantileIntegratedVarianceEffect_locationScale_pos_of_integrable
    (ν : ProbabilityMeasure ℝ) (μ b : ℝ) {κ : ℝ} (hκ : 0 < κ)
    (hs : StrictMonoOn (cdfQuantile ν) (Ioo 0 1)) (hν : Integrable id (ν : Measure ℝ)) :
    0 < quantileIntegratedVarianceEffect (locationScaleTraitLaw ν μ b κ) :=
  quantileIntegratedVarianceEffect_locationScale_pos ν μ b hκ hs
    (intervalIntegrable_cdfQuantile_gap_of_integrable ν hν)

end StatisticalGenetics
