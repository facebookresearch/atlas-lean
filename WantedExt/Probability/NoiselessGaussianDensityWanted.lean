/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.NoiselessGaussianDensity
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace WantedExt.Probability.NoiselessGaussianDensity

open MathlibExt.Probability.NoiselessGaussianDensity
open MathlibExt.Probability.SubsphereRegression (Signal Rows rowLabels)
open MathlibExt.Probability.SubsphereRegression.FixedStream (rowsLaw)

/-- The noiseless Gaussian model uses unit-sphere signals, ordered independent standard
Gaussian rows, and inner-product labels. Fresh rows are independent of the entire actual
signal/message/row law, including any message/row coupling. Observations are pushforwards
of that law. The separate independent row/label model has Gaussian rows times Lebesgue
label volume as its reference measure, and fixed-row labels have the signal pushforward law.

Rectangular smoothing uses closed coordinate cubes and normalization `(2δ)⁻ᵐ` for `δ > 0`.
Its exact candidate embeds the real limit of the real projections along `δ = 1/j`, with zero
when no real limit exists. Closed Euclidean-ball averages instead use an extended lower
limit along `δ = 1/(j+1)`. Gaussian regularization integrates the product of scalar Gaussian
kernels of variance `δ²`; its pointwise version takes a real limit along `1/j`, with zero
fallback. The final singular example separates these conventions. Equality almost everywhere
for Lebesgue labels need not persist under a singular comparison law.

These definitions are totalized for arbitrary measures. No product assumption is imposed on
`P`, even if its signal/row marginal happens to be a product. Measurability is supplied for
`W`; the fixed-row linear label maps and the observation maps are measurable.

Sources: [GaussianReplacement, lines 12–41 and 105–117][gr],
[MemoryPrecision, lines 163–219 and 255–278][mp],
[PosteriorReplicas, lines 14–33][pr], and [ProjectionMoments, lines 324–343][pm].

[gr]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/GaussianReplacement.lean#L12-L41
[mp]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MemoryPrecision.lean#L163-L278
[pr]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PosteriorReplicas.lean#L14-L33
[pm]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ProjectionMoments.lean#L324-L343 -/
public theorem_wanted noiselessGaussianModels (d m n : ℕ) (W : Type*) [MeasurableSpace W]
    (P : Measure (Experiment d m W)) (ρ : Measure (Signal d)) (μ : Measure (Space d))
    (A : Rows m d) (y : Labels m) (z : Space m) :
    (∀ s : Signal d, ‖s.val‖ = 1) ∧
    (∀ s : Space d, ∀ i : Fin m, rowLabels A s i = ⟪A i, s⟫) ∧
    rowsLaw (Space d) m = Measure.pi (fun _ : Fin m => stdGaussian (Space d)) ∧
    freshExtension P n = P.prod (rowsLaw (Space d) n) ∧
    (freshExtension P n).fst = P ∧
    (∀ p : Experiment d m W × Rows n d,
      joinRows p = (p.1.1, Fin.append p.1.2 p.2)) ∧
    appendRows P n = (P.prod (rowsLaw (Space d) n)).map joinRows ∧
    (∀ p : Experiment d m W,
      observe p = ((p.2, p.1.2), rowLabels p.2 p.1.1.val)) ∧
    observationLaw P = P.map observe ∧
    observationLaw (appendRows P n) =
      (P.prod (rowsLaw (Space d) n)).map (fun p => observe (joinRows p)) ∧
    independentRowLabelLaw μ m = ((rowsLaw (Space d) m).prod μ).map
      (fun p => (p.1, rowLabels p.1 p.2)) ∧
    rowLabelReference d m = (rowsLaw (Space d) m).prod (volume : Measure (Labels m)) ∧
    labelLaw ρ A Subtype.val = ρ.map (fun s => rowLabels A s.val) ∧
    labelLaw μ A id = μ.map (fun s => rowLabels A s) ∧
    (∀ δ : ℝ, 0 < δ →
      cubeAverage ρ A y δ = ENNReal.ofReal ((2 * δ)⁻¹ ^ m) *
        ρ {s | ∀ i, |rowLabels A s.val i - y i| ≤ δ}) ∧
    (∀ L : ℝ,
      Tendsto (fun j : ℕ => (cubeAverage ρ A y (1 / (j : ℝ))).toReal) atTop (𝓝 L) →
        exactCubeDensity ρ A y = ENNReal.ofReal L) ∧
    ((¬ ∃ L : ℝ,
      Tendsto (fun j : ℕ => (cubeAverage ρ A y (1 / (j : ℝ))).toReal) atTop (𝓝 L)) →
        exactCubeDensity ρ A y = 0) ∧
    (∀ s : Space d, ∀ i : Fin m, rowMap A s i = rowLabels A s i) ∧
    (∀ δ : ℝ, 0 < δ → ballAverage μ A z δ =
      (μ.map (rowMap A)) (Metric.closedBall z δ) /
        volume (Metric.closedBall (0 : Space m) δ)) ∧
    lowerBallDensity μ A z =
      liminf (fun j : ℕ => ballAverage μ A z (1 / ((j : ℝ) + 1))) atTop ∧
    (∀ δ : ℝ, 0 < δ → gaussianRegularization μ A y δ =
      ∫ s, ∏ i, gaussianPDFReal 0 ⟨δ ^ 2, sq_nonneg δ⟩ (y i - rowLabels A s i) ∂μ) ∧
    (∀ L : ℝ,
      Tendsto (fun j : ℕ => gaussianRegularization μ A y (1 / (j : ℝ))) atTop (𝓝 L) →
        pointwiseGaussianDensity μ A y = L) ∧
    ((¬ ∃ L : ℝ,
      Tendsto (fun j : ℕ => gaussianRegularization μ A y (1 / (j : ℝ))) atTop (𝓝 L)) →
        pointwiseGaussianDensity μ A y = 0) ∧
    (∃ (s : Signal 1) (B : Rows 1 1),
      let v := rowLabels B s.val
      exactCubeDensity (Measure.dirac s) B v = 0 ∧
      lowerBallDensity (Measure.dirac s.val) B (WithLp.toLp 2 v) = ∞ ∧
      pointwiseGaussianDensity (Measure.dirac s.val) B v = 0) ∧
    (∃ (ν : Measure (Labels 1)) (f g : Labels 1 → ℝ≥0∞),
      ν.MutuallySingular volume ∧ f =ᵐ[volume] g ∧ ¬ f =ᵐ[ν] g)

end WantedExt.Probability.NoiselessGaussianDensity
