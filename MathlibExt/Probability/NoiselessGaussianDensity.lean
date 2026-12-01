/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from the following files in the OpenAI math
repository (`openai/math`), revision `3344da59991ed94f9ba711217b29c1d760badfa6`:
`lean/ComparatorChallenges/GaussianReplacement.lean`, lines 12–41,
`lean/ComparatorChallenges/MemoryPrecision.lean`, lines 163–219 and 255–278,
`lean/ComparatorChallenges/PosteriorReplicas.lean`, lines 14–33, and
`lean/ComparatorChallenges/ProjectionMoments.lean`, lines 324–343.
Project authors (formalization catalog preamble): OpenAI.
The source files have no separate copyright notice.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/

module

public import MathlibExt.Probability.SubsphereRegressionModel
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Noiseless Gaussian row and label density models

An actual regression experiment carries the signal, message, and old rows jointly. Fresh rows
are appended independently to this entire experiment. Joint observations are obtained by a
pushforward, not by independently resampling the signal at each value of the message. For a
separate product experiment without a message, the row and label law has the usual reference
measure: the Gaussian row law times Lebesgue measure on the label coordinates.

The rectangular average uses a closed coordinate cube and a real sequential limit with zero
fallback. The ball average uses a closed Euclidean ball and an extended lower limit. Gaussian
regularization instead integrates the product Gaussian kernel against the ambient signal law.
These are different pointwise definitions, including on singular label laws.

## References

* OpenAI math benchmark, revision `3344da59991ed94f9ba711217b29c1d760badfa6`,
  `GaussianReplacement.lean` (row/label definitions and rectangular averages, lines 12–41),
  `MemoryPrecision.lean` (reference measure, projection, and Gaussian regularization, lines
  163–219 and 255–278), `PosteriorReplicas.lean` (lines 14–33), and `ProjectionMoments.lean`
  (Euclidean-ball lower density, lines 324–343).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace MathlibExt.Probability.NoiselessGaussianDensity

/-- The ambient Euclidean signal and row space in dimension `d`. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- A signal on the ambient Euclidean unit sphere. -/
abbrev Signal (d : ℕ) := Metric.sphere (0 : Space d) 1

/-- An ordered array of `m` rows in dimension `d`. -/
abbrev Rows (d m : ℕ) := Fin m → Space d

/-- An ordered array of `m` real labels, with product Lebesgue measure. -/
abbrev Labels (m : ℕ) := Fin m → ℝ

/-- The noiseless label of each row is its real inner product with the signal. -/
def labels {d m : ℕ} (A : Rows d m) (s : Space d) : Labels m := fun i => ⟪A i, s⟫

/-- Evaluation of all labels is jointly continuous in the rows and the signal. -/
theorem continuous_labels (d m : ℕ) :
    Continuous (fun p : Rows d m × Space d => labels p.1 p.2) := by
  apply continuous_pi
  intro i
  exact ((continuous_apply i).comp continuous_fst).inner continuous_snd

/-- The exact distribution of noiseless labels for a fixed set of rows and a signal map `s`. -/
noncomputable def labelLaw {Ω : Type*} [MeasurableSpace Ω] {d m : ℕ}
    (μ : Measure Ω) (A : Rows d m) (s : Ω → Space d) : Measure (Labels m) :=
  μ.map (fun x => labels A (s x))

/-- The mass of a measurable label event is the signal mass of its inverse image. -/
theorem labelLaw_apply {Ω : Type*} [MeasurableSpace Ω] {d m : ℕ} (μ : Measure Ω)
    (A : Rows d m) {s : Ω → Space d} (hs : Measurable s) {U : Set (Labels m)}
    (hU : MeasurableSet U) : labelLaw μ A s U = μ ((fun x => labels A (s x)) ⁻¹' U) :=
  Measure.map_apply ((continuous_labels d m).measurable.comp (measurable_const.prodMk hs)) hU

/-- A sample of the actual experiment consists of the unit signal, message, and old rows. -/
abbrev Experiment (d m : ℕ) (W : Type*) := Signal d × (W × Rows d m)

/-- Joint observation: retain the actual rows and message, and evaluate the labels at the signal. -/
def observe {d m : ℕ} {W : Type*} (x : Experiment d m W) : Rows d m × (W × Labels m) :=
  (x.2.2, x.2.1, labels x.2.2 x.1.val)

/-- The joint observation map is measurable for any measurable message space. -/
theorem measurable_observe {d m : ℕ} {W : Type*} [MeasurableSpace W] :
    Measurable (observe : Experiment d m W → Rows d m × (W × Labels m)) := by
  have hA : Measurable (fun x : Experiment d m W => x.2.2) :=
    measurable_snd.comp measurable_snd
  have hW : Measurable (fun x : Experiment d m W => x.2.1) :=
    measurable_fst.comp measurable_snd
  have hS : Measurable (fun x : Experiment d m W => x.1.val) :=
    measurable_subtype_coe.comp measurable_fst
  exact hA.prodMk (hW.prodMk ((continuous_labels d m).measurable.comp (hA.prodMk hS)))

/-- The joint row/message/label law pushes forward the entire given experiment, preserving any
coupling of the signal, message and rows. -/
noncomputable def observationLaw {d m : ℕ} {W : Type*} [MeasurableSpace W]
    (μ : Measure (Experiment d m W)) : Measure (Rows d m × (W × Labels m)) := μ.map observe

/-- A joint observation event is computed under the actual experiment, not a new product law. -/
theorem observationLaw_apply {d m : ℕ} {W : Type*} [MeasurableSpace W]
    (μ : Measure (Experiment d m W)) {U : Set (Rows d m × (W × Labels m))}
    (hU : MeasurableSet U) : observationLaw μ U = μ (observe ⁻¹' U) :=
  Measure.map_apply measurable_observe hU

/-- Draw `n` fresh Gaussian rows independently of all coordinates of the actual experiment. -/
noncomputable def freshExtension {d m : ℕ} {W : Type*} [MeasurableSpace W]
    (μ : Measure (Experiment d m W)) (n : ℕ) : Measure (Experiment d m W × Rows d n) :=
  μ.prod (SubsphereRegression.FixedStream.rowsLaw (Space d) n)

/-- Appending fresh Gaussian rows does not change the marginal of the original experiment. -/
theorem freshExtension_fst {d m : ℕ} {W : Type*} [MeasurableSpace W]
    (μ : Measure (Experiment d m W)) [SFinite μ] (n : ℕ) : (freshExtension μ n).fst = μ := by
  simp [freshExtension]

/-- Concatenate the old and fresh rows without changing either the signal or the message. -/
def joinRows {d m n : ℕ} {W : Type*} (p : Experiment d m W × Rows d n) :
    Experiment d (m + n) W :=
  (p.1.1, p.1.2.1, Fin.addCases p.1.2.2 p.2)

/-- Row concatenation is measurable: at every coordinate it is a projection of one input. -/
theorem measurable_joinRows {d m n : ℕ} {W : Type*} [MeasurableSpace W] :
    Measurable (joinRows : Experiment d m W × Rows d n → Experiment d (m + n) W) := by
  have hold : Measurable (fun p : Experiment d m W × Rows d n => p.1.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_fst)
  have hW : Measurable (fun p : Experiment d m W × Rows d n => p.1.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_fst)
  have hrows : Measurable (fun p : Experiment d m W × Rows d n =>
      (Fin.addCases p.1.2.2 p.2 : Rows d (m + n))) := by
    refine measurable_pi_iff.mpr fun i => Fin.addCases ?_ ?_ i
    · intro j
      simpa [Function.comp_def] using (measurable_pi_apply j).comp hold
    · intro j
      simpa [Function.comp_def] using (measurable_pi_apply j).comp (measurable_snd :
        Measurable (Prod.snd : Experiment d m W × Rows d n → Rows d n))
  exact (measurable_fst.comp measurable_fst).prodMk (hW.prodMk hrows)

/-- The extended experiment has the same signal and message, and the concatenated rows. -/
noncomputable def appendRows {d m : ℕ} {W : Type*} [MeasurableSpace W]
    (μ : Measure (Experiment d m W)) (n : ℕ) : Measure (Experiment d (m + n) W) :=
  (freshExtension μ n).map joinRows

/-- The joint row/label law of a separate experiment whose rows are independent of the signal. -/
noncomputable def independentRowLabelLaw {d : ℕ} (μ : Measure (Space d)) (m : ℕ) :
    Measure (Rows d m × Labels m) :=
  ((SubsphereRegression.FixedStream.rowsLaw (Space d) m).prod μ).map
    (fun p => (p.1, labels p.1 p.2))

/-- The row/label reference measure is independent Gaussian rows times Lebesgue label volume. -/
noncomputable def rowLabelReference (d m : ℕ) : Measure (Rows d m × Labels m) :=
  (SubsphereRegression.FixedStream.rowsLaw (Space d) m).prod volume

/-- A closed coordinate cube of radius `δ` about `y`. Points on the boundary are included. -/
def closedLabelCube {m : ℕ} (y : Labels m) (δ : ℝ) : Set (Labels m) :=
  {z | ∀ i, |z i - y i| ≤ δ}

/-- A closed coordinate cube is a measurable label event. -/
theorem measurableSet_closedLabelCube {m : ℕ} (y : Labels m) (δ : ℝ) :
    MeasurableSet (closedLabelCube y δ) := by
  have h : closedLabelCube y δ = ⋂ i, {z : Labels m | |z i - y i| ≤ δ} := by
    ext z
    simp [closedLabelCube]
  rw [h]
  refine MeasurableSet.iInter fun i => ?_
  have hsub : Measurable (fun z : Labels m => z i - y i) :=
    (measurable_pi_apply i).sub measurable_const
  exact measurableSet_Iic.preimage (continuous_abs.measurable.comp hsub)

/-- The rectangular average is the mass of the closed label cube times `(2δ)⁻ᵐ` for `δ > 0`.
For all real radii the expression uses totalized real inverse followed by `ENNReal.ofReal`. -/
noncomputable def cubeAverage {d m : ℕ} (ρ : Measure (Signal d)) (A : Rows d m)
    (y : Labels m) (δ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 * δ)⁻¹ ^ m) * labelLaw ρ A Subtype.val (closedLabelCube y δ)

/-- A real sequence has its unique real limit when it converges, and otherwise has value zero. -/
noncomputable def realLimitOrZero (f : ℕ → ℝ) : ℝ := by
  classical
  exact if h : ∃ L, Tendsto f atTop (𝓝 L) then h.choose else 0

/-- A convergent sequence gives its real limit, independently of the witness chosen. -/
theorem realLimitOrZero_of_tendsto {f : ℕ → ℝ} {L : ℝ} (h : Tendsto f atTop (𝓝 L)) :
    realLimitOrZero f = L := by
  classical
  have hex : ∃ l : ℝ, Tendsto f atTop (𝓝 l) := ⟨L, h⟩
  rw [realLimitOrZero, dite_eq_left hex]
  exact tendsto_nhds_unique hex.choose_spec h

/-- A sequence with no real limit gives zero by the totalization convention. -/
theorem realLimitOrZero_of_not_tendsto {f : ℕ → ℝ}
    (h : ¬ ∃ L, Tendsto f atTop (𝓝 L)) : realLimitOrZero f = 0 := by
  classical
  unfold realLimitOrZero
  exact dite_eq_right h

/-- Take the real limit of the real projections of the cube averages along `δ = 1 / j`,
using zero if there is no real limit, and embed the result into `ℝ≥0∞`. -/
noncomputable def exactCubeDensity {d m : ℕ} (ρ : Measure (Signal d)) (A : Rows d m)
    (y : Labels m) : ℝ≥0∞ :=
  ENNReal.ofReal (realLimitOrZero fun j => (cubeAverage ρ A y (1 / (j : ℝ))).toReal)

/-- The fixed-row continuous linear map into Euclidean label space. -/
noncomputable def rowMap {d m : ℕ} (A : Rows d m) : Space d →L[ℝ] Space m :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i => innerSL ℝ (A i)))

/-- The ball average is the mass of the closed Euclidean label ball over its Lebesgue volume. -/
noncomputable def ballAverage {d m : ℕ} (μ : Measure (Space d)) (A : Rows d m)
    (y : Space m) (δ : ℝ) : ℝ≥0∞ :=
  (μ.map (rowMap A)) (Metric.closedBall y δ) / volume (Metric.closedBall (0 : Space m) δ)

/-- The ball-based lower density is the extended lower limit along `δ = 1 / (j + 1)`. -/
noncomputable def lowerBallDensity {d m : ℕ} (μ : Measure (Space d)) (A : Rows d m)
    (y : Space m) : ℝ≥0∞ :=
  liminf (fun j : ℕ => ballAverage μ A y (1 / ((j : ℝ) + 1))) atTop

/-- Gaussian regularization integrates the product of centered scalar Gaussian densities at
label residuals, with variance `δ²` in each coordinate, against the ambient signal measure. -/
noncomputable def gaussianRegularization {d m : ℕ} (μ : Measure (Space d)) (A : Rows d m)
    (y : Labels m) (δ : ℝ) : ℝ :=
  ∫ s, ∏ i, gaussianPDFReal 0 ⟨δ ^ 2, sq_nonneg δ⟩ (y i - labels A s i) ∂μ

/-- The pointwise Gaussian density is the real limit of the Gaussian regularizations along
`δ = 1 / j`, or zero when that real limit does not exist. -/
noncomputable def pointwiseGaussianDensity {d m : ℕ} (μ : Measure (Space d)) (A : Rows d m)
    (y : Labels m) : ℝ :=
  realLimitOrZero fun j => gaussianRegularization μ A y (1 / (j : ℝ))

end MathlibExt.Probability.NoiselessGaussianDensity
