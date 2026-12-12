/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`lean/ComparatorChallenges/SubsphereCurrent.lean` (OpenAI, openai/math at
3344da59991ed94f9ba711217b29c1d760badfa6):
The source file and the applicable license files name no copyright holder.
Licensed under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0). Authors: OpenAI.
Adapted portions: the spherical normalization, affine and weighted test definitions,
and the fixed-stream data, row law, recursion, terminal mixture, Borel rules and suffix.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Affine subsphere tests and fixed-horizon Gaussian streams

The tests translate and dilate the unit sphere of a subspace inside the ambient unit sphere.
The weighted functional lower-integrates on the subspace sphere, even for nonmeasurable inputs.
A fixed-horizon stream binds state PMFs along exact labelled rows. On a countable state type
with measurable singletons, its terminal output measure mixes the statewise ambient probability
measures. Borel transition atoms and statewise unit concentration are separate conditions; the
latter is for angular suffix bounds, not for Euclidean-radius bounds. There are no stopping
actions or assumptions about joint seed experiments.

## References

* OpenAI, `SubsphereCurrent.lean`, lines 120–165 (affine tests and the weighted functional),
  237–274 (fixed streams), and 278–317 (the two uses of the model):
  https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SubsphereCurrent.lean
* OpenAI, *Subsphere methods for memory–sample lower bounds in noiseless Gaussian regression*
  (September 27, 2026), equation (2), equation (31), and Propositions 7.1 and 8.1.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace MathlibExt.Probability.SubsphereRegression

/-- **Affine subsphere test.** An `n`-dimensional linear subspace `V` of `ℝᵈ`, a center
`a ∈ Vᗮ`, and a positive radius `r` with `‖a‖² + r² = 1`. Here `n` is the dimension of `V`,
not of its sphere, and may be zero. See `SubsphereCurrent.lean`, lines 125–132. -/
structure AffineTest (d n : ℕ) where
  /-- The linear subspace whose sphere is used in the test. -/
  space : Submodule ℝ (EuclideanSpace ℝ (Fin d))
  /-- The dimension of the linear subspace. -/
  dimension : Module.finrank ℝ space = n
  /-- The center of the affine subsphere. -/
  center : EuclideanSpace ℝ (Fin d)
  /-- The center is orthogonal to the subspace. -/
  perpendicular : center ∈ spaceᗮ
  /-- The radius of the affine subsphere. -/
  radius : ℝ
  /-- The radius is strictly positive. -/
  radius_pos : 0 < radius
  /-- The affine subsphere lies at unit distance from the ambient origin. -/
  norm_center_sq_add_radius_sq : ‖center‖ ^ 2 + radius ^ 2 = 1

namespace AffineTest

variable {d n : ℕ} (A : AffineTest d n)

/-- **Affine point.** Map a unit vector `u` of the test subspace to `a + r • u` on the ambient
unit sphere. See `SubsphereCurrent.lean`, lines 134–135 and 150–161. -/
@[expose] def point (u : Metric.sphere (0 : A.space) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  refine ⟨A.center + A.radius • (u.val : EuclideanSpace ℝ (Fin d)),
    mem_sphere_zero_iff_norm.mpr ?_⟩
  have hu : ‖(u.val : EuclideanSpace ℝ (Fin d))‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
  have horth := Submodule.inner_left_of_mem_orthogonal u.val.property A.perpendicular
  have horth' : ⟪A.center, A.radius • (u.val : EuclideanSpace ℝ (Fin d))⟫ = 0 := by
    rw [real_inner_smul_right, horth, mul_zero]
  have hsq : ‖A.center + A.radius • (u.val : EuclideanSpace ℝ (Fin d))‖ ^ 2 = 1 := by
    rw [pow_two, norm_add_sq_eq_norm_sq_add_norm_sq_real horth', norm_smul, Real.norm_eq_abs,
      abs_of_pos A.radius_pos, hu, mul_one, ← pow_two, ← pow_two, A.norm_center_sq_add_radius_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (hsq.trans (one_pow 2).symm)

/-- **Affine point coordinates.** The ambient vector underlying the test point is the center
plus the radius times the input unit vector. -/
theorem coe_point (u : Metric.sphere (0 : A.space) 1) :
    (A.point u : EuclideanSpace ℝ (Fin d)) =
      A.center + A.radius • (u.val : EuclideanSpace ℝ (Fin d)) := rfl

/-- **Continuity of the affine point map.** The map from the test subspace's unit sphere to
the ambient unit sphere is continuous. -/
theorem continuous_point : Continuous A.point := by
  have hc : Continuous (fun u : Metric.sphere (0 : A.space) 1 ↦
      (u.val : EuclideanSpace ℝ (Fin d))) := continuous_subtype_val.comp continuous_subtype_val
  exact (continuous_const.add (hc.const_smul A.radius)).subtype_mk _

/-- **Injectivity of the affine point map.** Distinct unit vectors in the test subspace give
distinct points on the ambient unit sphere. -/
theorem point_injective : Function.Injective A.point := by
  intro u v huv
  have h := congrArg Subtype.val huv
  rw [A.coe_point, A.coe_point] at h
  exact Subtype.ext (Subtype.ext ((smul_right_injective _ A.radius_pos.ne') (add_left_cancel h)))

/-- **Measurable embedding of an affine subsphere.** The affine point map is a measurable
embedding from the subspace unit sphere into the ambient unit sphere. -/
theorem measurableEmbedding_point : MeasurableEmbedding A.point := by
  let : ProperSpace A.space := FiniteDimensional.proper_real A.space
  let : CompactSpace (Metric.sphere (0 : A.space) 1) := Metric.sphere.compactSpace 0 1
  exact (A.continuous_point.isClosedEmbedding A.point_injective).measurableEmbedding

private noncomputable def directionLaw : Measure (Metric.sphere (0 : A.space) 1) :=
  let σ := (volume : Measure A.space).toSphere
  (σ Set.univ)⁻¹ • σ

/-- **Affine test measure.** Push forward spherical volume on the subspace unit sphere,
divided by its total mass, by the affine point map. For `n = 0` the sphere is empty and the
measure is zero. See `SubsphereCurrent.lean`, lines 120–123 and 150–165. -/
noncomputable def law : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  (directionLaw A).map A.point

/-- **Mass of an affine test event.** For measurable `s`, its test mass is the ratio of spherical
volume of the inverse image to total spherical volume (zero if the latter is zero). -/
theorem law_apply {s : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hs : MeasurableSet s) :
    A.law s = ((volume : Measure A.space).toSphere Set.univ)⁻¹ *
      (volume : Measure A.space).toSphere (A.point ⁻¹' s) := by
  rw [law, Measure.map_apply A.continuous_point.measurable hs]
  rfl

/-- **Positive-dimensional affine test probability.** For `0 < n` the affine test measure
has total mass one. -/
theorem isProbabilityMeasure_law (hn : 0 < n) : IsProbabilityMeasure A.law := by
  refine ⟨?_⟩
  rw [A.law_apply MeasurableSet.univ, Set.preimage_univ]
  apply ENNReal.inv_mul_cancel
  · rw [Measure.measure_univ_ne_zero]
    intro h
    have hz := (Measure.toSphere_eq_zero_iff_finrank volume).mp h
    exact hn.ne' (A.dimension.symm.trans hz)
  · exact measure_ne_top _ _

/-- **Zero-dimensional affine test measure.** A test with zero-dimensional subspace has zero
mass on every event. -/
theorem law_eq_zero (A : AffineTest d 0) : A.law = 0 := by
  ext s hs
  rw [A.law_apply hs, (Measure.toSphere_eq_zero_iff_finrank volume).mpr A.dimension]
  simp

/-- **Affine test lower mean.** Lower-integrate `g(a + r • u)` over normalized spherical
volume on the subspace unit sphere. No measurability of `g` is required; the result is zero in
dimension zero. See `SubsphereCurrent.lean`, lines 163–165. -/
noncomputable def lowerMean (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ u, g (A.point u) ∂(directionLaw A)

/-- **Pushforward formula for the lower mean.** For any integrand, the lower mean is its lower
integral against the affine test measure on the ambient sphere. -/
theorem lowerMean_eq_lintegral_law
    (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ≥0∞) :
    A.lowerMean g = ∫⁻ x, g x ∂A.law :=
  (A.measurableEmbedding_point.lintegral_map g).symm

end AffineTest

/-- **Radius-weighted subsphere functional.** For an arbitrary nonnegative extended-real
function `g` on the unit sphere of `ℝᵈ`, take the supremum over the `n`-dimensional tests of
`r ^ (d / 16)` times the test's lower mean. The exponent uses real division. The empty supremum
is zero. See `SubsphereCurrent.lean`, lines 163–165 and manuscript equation (31). -/
noncomputable def radiusWeightedFunctional {d : ℕ} (n : ℕ)
    (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ A : AffineTest d n, (ENNReal.ofReal A.radius) ^ ((d : ℝ) / 16) * A.lowerMean g

/-- **Upper bounds for the weighted functional.** A bound holds exactly when it holds for the
weighted lower mean of every test of the specified dimension. -/
theorem radiusWeightedFunctional_le_iff {d n : ℕ}
    {g : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ≥0∞} {b : ℝ≥0∞} :
    radiusWeightedFunctional n g ≤ b ↔
      ∀ A : AffineTest d n, (ENNReal.ofReal A.radius) ^ ((d : ℝ) / 16) * A.lowerMean g ≤ b :=
  iSup_le_iff

/-- **Fixed-horizon regression stream.** A horizon `T` rule has an initial PMF, time-indexed
transition PMFs on row/label pairs, and a probability measure on the ambient space for each
terminal state. The state type need not be finite or carry a measurable structure. There is no
stop bit and no unit-output or transition-measurability hypothesis in the data.
See `SubsphereCurrent.lean`, lines 241–245, 248–250 and 267–274. -/
structure FixedStream (E J : Type*) [MeasurableSpace E] (T : ℕ) where
  /-- The initial state distribution. -/
  initial : PMF J
  /-- The distribution of the next state given the time, previous state and labelled row. -/
  transition : ℕ → J → (E × ℝ) → PMF J
  /-- The ambient output measure at a terminal state. -/
  output : J → Measure E
  /-- The output measure at each state is a probability measure. -/
  output_probability : ∀ q, IsProbabilityMeasure (output q)

namespace FixedStream

variable {E J : Type*} [MeasurableSpace E] {T : ℕ}

/-- **Independent Gaussian rows.** The law of the `T` rows is the product of standard
Gaussian measures on the finite-dimensional real inner product space `E` with its Borel
measurable structure. For `T = 0` it is the product over the empty index type.
See `SubsphereCurrent.lean`, lines 237–239. -/
noncomputable def rowsLaw (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (T : ℕ) : Measure (Fin T → E) :=
  Measure.pi fun _ : Fin T ↦ stdGaussian E

/-- **Gaussian row probability.** The independent Gaussian row law has total mass one,
including at horizon zero. -/
instance isProbabilityMeasure_rowsLaw (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (T : ℕ) :
    IsProbabilityMeasure (rowsLaw E T) := by
  unfold rowsLaw
  infer_instance

/-- **Gaussian row rectangles.** For a rectangle with arbitrary sides, its mass under the row
law is the product of the individual standard Gaussian masses. At horizon zero this is the
empty product. -/
theorem rowsLaw_pi [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [BorelSpace E] (s : Fin T → Set E) :
    rowsLaw E T (Set.univ.pi s) = ∏ i, stdGaussian E (s i) :=
  Measure.pi_pi _ s

/-- **Borel transition rules.** For each time, source state and destination state, the
transition atom is measurable as a function of the row/label pair, for the supplied
σ-algebras; this is Borel measurability when the ambient measurable structure is Borel. This
is a separate condition, not completion with respect to a reference law. See
`SubsphereCurrent.lean`, lines 267–268. -/
def BorelRules (L : FixedStream E J T) : Prop :=
  ∀ t q a, Measurable (fun obs ↦ L.transition t q obs a)

/-- **Characterization of Borel rules.** The condition is equivalent to measurability of
all transition atom maps. -/
theorem borelRules_iff (L : FixedStream E J T) :
    L.BorelRules ↔ ∀ t q a, Measurable (fun obs ↦ L.transition t q obs a) :=
  Iff.rfl

/-- **Suffix rule.** The new horizon is `k`, the initial PMF is a point mass at `v`, and
local time `t` uses original time `offset + t`. The terminal state outputs are unchanged.
The rule is defined for all offsets and lengths, since transitions are indexed by all
natural numbers. See `SubsphereCurrent.lean`, lines 270–274. -/
@[expose] noncomputable def suffix (L : FixedStream E J T) (offset k : ℕ) (v : J) :
    FixedStream E J k where
  initial := PMF.pure v
  transition t := L.transition (offset + t)
  output := L.output
  output_probability := L.output_probability

/-- **Suffix initial distribution.** The initial distribution is the specified point mass. -/
theorem suffix_initial (L : FixedStream E J T) (offset k : ℕ) (v : J) :
    (L.suffix offset k v).initial = PMF.pure v := rfl

/-- **Suffix transition.** At time `t` the suffix uses the original transition at `offset + t`. -/
theorem suffix_transition (L : FixedStream E J T) (offset k : ℕ) (v : J) (t : ℕ) (q : J)
    (obs : E × ℝ) :
    (L.suffix offset k v).transition t q obs = L.transition (offset + t) q obs := rfl

/-- **Suffix output.** The suffix has the same output measure as the original rule at each state. -/
theorem suffix_output (L : FixedStream E J T) (offset k : ℕ) (v q : J) :
    (L.suffix offset k v).output q = L.output q := rfl

variable [NormedAddCommGroup E]

/-- **Unit output concentration.** The output has unit norm almost surely for each state.
This extra condition is used for the angular suffix bound; ambient probability outputs alone
are allowed for the Euclidean-radius bound. See `SubsphereCurrent.lean`, lines 278–291 and
303–317. -/
def UnitConcentrated (L : FixedStream E J T) : Prop :=
  ∀ q, ∀ᵐ y ∂L.output q, ‖y‖ = 1

/-- **Characterization of unit output concentration.** At each state the output law has
mass one on the unit-norm set. -/
theorem unitConcentrated_iff [BorelSpace E] (L : FixedStream E J T) :
    L.UnitConcentrated ↔ ∀ q, L.output q {y | ‖y‖ = 1} = 1 := by
  have hs : MeasurableSet {y : E | ‖y‖ = 1} :=
    (isClosed_eq continuous_norm continuous_const).measurableSet
  unfold UnitConcentrated
  exact forall_congr' fun q ↦ by
    have := L.output_probability q
    exact mem_ae_iff_prob_eq_one hs

variable [InnerProductSpace ℝ E]

/-- **Fixed-stream execution.** Given a signal `s` and a fixed row array `x`, start at the
initial PMF. For `i < T`, bind the time-`i+1` transition on `(x i, ⟪x i, s⟫)` to obtain the
next PMF. From `T` onward the PMF stays unchanged. See `SubsphereCurrent.lean`, lines 252–256. -/
@[expose] noncomputable def run (L : FixedStream E J T) (s : E) (x : Fin T → E) : ℕ → PMF J
  | 0 => L.initial
  | i + 1 => if hi : i < T then
      (L.run s x i).bind fun q ↦ L.transition (i + 1) q (x ⟨i, hi⟩, ⟪x ⟨i, hi⟩, s⟫)
    else L.run s x i

/-- **Execution at time zero.** The state law is the initial PMF. -/
theorem run_zero (L : FixedStream E J T) (s : E) (x : Fin T → E) : L.run s x 0 = L.initial := rfl

/-- **Execution of an available row.** Row `i` is labelled by the exact inner product and
fed into the transition at time `i + 1`. -/
theorem run_succ (L : FixedStream E J T) (s : E) (x : Fin T → E) (i : ℕ) (hi : i < T) :
    L.run s x (i + 1) = (L.run s x i).bind
      (fun q ↦ L.transition (i + 1) q (x ⟨i, hi⟩, ⟪x ⟨i, hi⟩, s⟫)) := by
  rw [run, dite_eq_left hi]

/-- **Execution after the horizon.** No transition is taken when the row index is at least `T`. -/
theorem run_succ_of_le (L : FixedStream E J T) (s : E) (x : Fin T → E) {i : ℕ} (hi : T ≤ i) :
    L.run s x (i + 1) = L.run s x i := by
  rw [run, dite_eq_right (Nat.not_lt.mpr hi)]

/-- **Terminal output law.** When the state type has measurable singletons, the setting of
`outputLaw_apply` and `isProbabilityMeasure_outputLaw`, this is the mixture of the ambient output
measures by the PMF at the horizon, conditional on the signal and row array. Without appropriate
measurability of the output kernel, this mixture interpretation is not guaranteed. See
`SubsphereCurrent.lean`, lines 258–259. -/
noncomputable def outputLaw [MeasurableSpace J] (L : FixedStream E J T) (s : E) (x : Fin T → E) :
    Measure E :=
  (L.run s x T).toMeasure.bind L.output

variable [MeasurableSpace J] [MeasurableSingletonClass J]

/-- **Terminal output mass.** On a finite state type with measurable singletons, a measurable
event has mass equal to the sum of its statewise masses weighted by the terminal state
probabilities. -/
theorem outputLaw_apply [Fintype J] (L : FixedStream E J T) (s : E) (x : Fin T → E) {B : Set E}
    (hB : MeasurableSet B) :
    L.outputLaw s x B = ∑ q, L.run s x T q * L.output q B := by
  rw [outputLaw, Measure.bind_apply hB (measurable_of_countable L.output).aemeasurable,
    lintegral_fintype]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), mul_comm]

/-- **Terminal output probability.** On a countable state type with measurable singletons,
the terminal mixture is a probability measure, with no unit concentration required. -/
instance isProbabilityMeasure_outputLaw [Countable J] (L : FixedStream E J T) (s : E)
    (x : Fin T → E) : IsProbabilityMeasure (L.outputLaw s x) where
  measure_univ := by
    rw [outputLaw, Measure.bind_apply MeasurableSet.univ
      (measurable_of_countable L.output).aemeasurable]
    have h (q : J) : L.output q Set.univ = 1 := (L.output_probability q).measure_univ
    simp [h]

end FixedStream
end MathlibExt.Probability.SubsphereRegression
