/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The model definitions restated below are imported from
`MathlibExt.Probability.NoiselessGaussianDensity`. That module adapts definitions from
`openai/math`, revision `3344da59991ed94f9ba711217b29c1d760badfa6`, in:
* `lean/ComparatorChallenges/GaussianReplacement.lean`, lines 32–41, 105–107, 114–117, 220–222;
* `lean/ComparatorChallenges/MemoryPrecision.lean`, lines 163–219, 255–278;
* `lean/ComparatorChallenges/PosteriorReplicas.lean`, lines 14–33;
* `lean/ComparatorChallenges/ProjectionMoments.lean`, lines 324–343.
Project authors: OpenAI. The source files have no separate copyright notice.
Source license: Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/

module

public import MathlibExt.Probability.NoiselessGaussianDensity
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Noiseless Gaussian model identities and singular densities

`WantedExt.Probability.NoiselessGaussianDensity.noiselessGaussianModels` gives the model
identities and smoothing conventions for arbitrary input measures. Its one-dimensional Dirac
example separates the cube and Gaussian real-limit fallbacks from the infinite lower-ball
density. A singular comparison measure also separates almost-everywhere equal label functions.

## Main results

* `WantedExt.Probability.NoiselessGaussianDensity.noiselessGaussianModels`

## References

* OpenAI math benchmark, revision `3344da59991ed94f9ba711217b29c1d760badfa6`,
  `GaussianReplacement.lean` (rectangular averages, lines 32–41; actual experiment,
  observation, and aligned rows, lines 105–107, 114–117 and 220–222),
  `MemoryPrecision.lean` (reference measure, projection, and Gaussian regularization, lines
  163–219 and 255–278), `PosteriorReplicas.lean` (lines 14–33), and `ProjectionMoments.lean`
  (Euclidean-ball lower density, lines 324–343).
-/

public section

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
public theorem noiselessGaussianModels (d m n : ℕ) (W : Type*) [MeasurableSpace W]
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
    := by
  classical
  refine ⟨(fun s => ?_), (fun s i => rfl), (Measure.pi_eq (fun U _ =>
      MathlibExt.Probability.SubsphereRegression.FixedStream.rowsLaw_pi U)).symm,
    rfl, freshExtension_fst P n,
    (fun p => rfl), rfl, (fun p => rfl), rfl, ?_, rfl, rfl, rfl, rfl, ?_, ?_, ?_,
    (fun s i => rfl), (fun δ hδ => rfl), rfl, (fun δ hδ => rfl), ?_, ?_, ?_, ?_⟩
  · simp
  · rw [observationLaw, appendRows, freshExtension,
      Measure.map_map measurable_observe measurable_joinRows]
    rfl
  · intro δ hδ
    rw [cubeAverage, labelLaw_apply _ _ measurable_subtype_coe
      (measurableSet_closedLabelCube y δ)]
    rfl
  · intro L hL
    exact congrArg ENNReal.ofReal (realLimitOrZero_of_tendsto hL)
  · intro h
    simp only [exactCubeDensity, realLimitOrZero_of_not_tendsto h, ENNReal.ofReal_zero]
  · intro L hL
    exact realLimitOrZero_of_tendsto hL
  · intro h
    exact realLimitOrZero_of_not_tendsto h
  · let s : Signal 1 := ⟨WithLp.toLp 2 (fun _ => (1 : ℝ)), by
      simp [PiLp.norm_eq_of_L2]⟩
    let B : Rows 1 1 := fun _ => s.val
    let v := rowLabels B s.val
    have hc : Tendsto (fun j : ℕ =>
        (cubeAverage (Measure.dirac s) B v (1 / (j : ℝ))).toReal) atTop atTop := by
      refine (tendsto_natCast_atTop_atTop.atTop_div_const
        (by norm_num : (0 : ℝ) < 2)).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with j hj
      have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
      have hm : labelLaw (Measure.dirac s) B Subtype.val
          (closedLabelCube v (1 / (j : ℝ))) = 1 := by
        rw [labelLaw, Measure.map_dirac]
        apply Measure.dirac_apply_of_mem
        intro i
        simp only [v, sub_self, abs_zero]
        positivity
      rw [cubeAverage, hm, pow_one, mul_one, ENNReal.toReal_ofReal (by positivity)]
      field_simp
    have hrow : rowMap B s.val = WithLp.toLp 2 v := rfl
    have hb : Tendsto (fun j : ℕ => ballAverage (Measure.dirac s.val) B
        (WithLp.toLp 2 v) (1 / ((j : ℝ) + 1))) atTop (𝓝 ∞) := by
      have ht : Tendsto (fun j : ℕ => ((j : ℝ) + 1) / 2) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const (by norm_num)
      refine (ENNReal.tendsto_ofReal_nhds_top.mpr ht).congr' (Eventually.of_forall fun j => ?_)
      have hj : 0 < (j : ℝ) + 1 := by positivity
      have hv : volume (Metric.closedBall (0 : Space 1) (1 / ((j : ℝ) + 1))) =
          ENNReal.ofReal (2 * (1 / ((j : ℝ) + 1))) := by
        rw [InnerProductSpace.volume_closedBall_of_dim_odd (k := 0) (by simp)]
        norm_num
        rw [mul_comm]
      change ENNReal.ofReal (((j : ℝ) + 1) / 2) = ballAverage (Measure.dirac s.val) B
        (WithLp.toLp 2 v) (1 / ((j : ℝ) + 1))
      rw [ballAverage, Measure.map_dirac, hrow,
        Measure.dirac_apply_of_mem (Metric.mem_closedBall_self (by positivity)), hv, one_div,
        ← ENNReal.ofReal_inv_of_pos (by positivity)]
      congr 1
      field_simp
    have hg : Tendsto (fun j : ℕ => gaussianRegularization (Measure.dirac s.val) B v
        (1 / (j : ℝ))) atTop atTop := by
      have hπ : 0 < Real.sqrt (2 * Real.pi) := by positivity
      refine (tendsto_natCast_atTop_atTop.atTop_div_const hπ).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with j hj
      have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
      rw [gaussianRegularization, integral_dirac, Fin.prod_univ_one]
      let variance : NNReal := ⟨(1 / (j : ℝ)) ^ 2, sq_nonneg _⟩
      change (j : ℝ) / Real.sqrt (2 * Real.pi) = gaussianPDFReal 0 variance (v 0 - v 0)
      rw [sub_self, congrFun (gaussianPDFReal_def 0 variance) 0]
      change (j : ℝ) / Real.sqrt (2 * Real.pi) =
        (Real.sqrt (2 * Real.pi * (1 / (j : ℝ)) ^ 2))⁻¹ *
          Real.exp (-(0 - 0) ^ 2 / (2 * (1 / (j : ℝ)) ^ 2))
      simp only [sub_self, zero_pow (by decide : 2 ≠ 0), neg_zero, zero_div,
        Real.exp_zero, mul_one]
      rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi), Real.sqrt_sq (by positivity)]
      field_simp
    refine ⟨s, B, ?_, hb.liminf_eq, ?_⟩
    · unfold exactCubeDensity
      rw [realLimitOrZero_of_not_tendsto (fun ⟨L, hL⟩ =>
        not_tendsto_nhds_of_tendsto_atTop hc L hL), ENNReal.ofReal_zero]
    · exact realLimitOrZero_of_not_tendsto (fun ⟨L, hL⟩ =>
        not_tendsto_nhds_of_tendsto_atTop hg L hL)
  · let a : Labels 1 := fun _ => 0
    refine ⟨Measure.dirac a, (fun _ => 0), ({a} : Set (Labels 1)).indicator (fun _ => 1),
      mutuallySingular_dirac a volume, ?_, ?_⟩
    · have ha : ∀ᵐ x ∂(volume : Measure (Labels 1)), x ≠ a := by
        rw [ae_iff]
        simpa only [not_not, Set.ofPred_eq_eq_singleton] using measure_singleton a
      filter_upwards [ha] with x hx
      simp [hx]
    · simp [Filter.EventuallyEq, ae_dirac_eq]

end WantedExt.Probability.NoiselessGaussianDensity
