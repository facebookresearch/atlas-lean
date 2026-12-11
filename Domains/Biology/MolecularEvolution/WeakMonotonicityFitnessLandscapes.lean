/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Comparing fitness and distance near a center

On a positive-mass sphere where fitness is integrable, its conditional mean is the integral
against the normalized restriction to the sphere. The dual average conditions on a fitness level.
Pointwise fitness order on a ball forces fitness to be constant on each of its spheres. Thus
averaging on a nonnull sphere preserves the original score, including at tied distances.

For the probability of a comparison, the law choosing the other index of a sequence is explicit.
This distinguishes averaging fitness over a sphere from sampling a pair of points to compare.
-/

@[expose] public section

namespace Domains.Biology.MolecularEvolution.FitnessLandscape

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

variable {Ω : Type*} [PseudoMetricSpace Ω]

/-- For a measure `μ` on a measurable pseudometric space, a real fitness `f`, a center `c` and a
point `a`, average `f` on the whole sphere of radius `dist a c` about `c`. This is the conditional
mean when the sphere is measurable, its mass is positive and finite, and `f` is integrable there.
The integral average is zero for zero or infinite mass or nonintegrable `f`.

Sources: R. V. Belavkin et al., “Monotonicity of fitness landscapes and mutation rate control”,
J. Math. Biol. 73 (2016), 1491–1524, “Monotonicity of fitness and distance”,
https://doi.org/10.1007/s00285-016-0995-3. -/
noncomputable def sphereMeanFitness [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ) (c a : Ω) : ℝ :=
  ⨍ x in sphere c (dist a c), f x ∂μ

/-- For a measure `μ` on a measurable pseudometric space, real fitness `f` and points `c, a`,
average distance to `c` over the whole level `{x | f x = f a}`. This is the conditional mean
when the level is measurable, its mass is positive and finite, and the distance is integrable
there. The integral average is zero for zero or infinite mass or nonintegrable distance.

Sources: R. V. Belavkin et al., “Monotonicity of fitness landscapes and mutation rate control”,
J. Math. Biol. 73 (2016), 1491–1524, “Monotonicity of fitness and distance”,
https://doi.org/10.1007/s00285-016-0995-3. -/
noncomputable def levelMeanDistance [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ) (c a : Ω) : ℝ :=
  ⨍ x in {y | f y = f a}, dist x c ∂μ

/-- On the closed ball of radius `R` about `c` in a pseudometric space, the real fitness `f`
orders points by distance if `dist b c ≤ dist a c` implies `f a ≤ f b` for all points `a, b`
in the ball. Tied distances are compared in both directions. Local monotonicity asks for this
condition for some `R > 0`.

Sources: R. V. Belavkin et al., “Monotonicity of fitness landscapes and mutation rate control”,
J. Math. Biol. 73 (2016), 1491–1524, “Monotonicity of fitness and distance”,
https://doi.org/10.1007/s00285-016-0995-3. -/
def FitnessOrderedOnBall (f : Ω → ℝ) (c : Ω) (R : ℝ) : Prop :=
  ∀ ⦃a⦄, a ∈ closedBall c R → ∀ ⦃b⦄, b ∈ closedBall c R → dist b c ≤ dist a c → f a ≤ f b

/-- Let `μ` be a finite measure on a pseudometric space with measurable open sets. If real fitness
`f` is ordered by distance on the closed ball of center `c` and radius `R`, and `a` belongs to the
ball with a positive-mass sphere at radius `dist a c`, the sphere mean equals `f a`.

Sources: R. V. Belavkin et al., “Monotonicity of fitness landscapes and mutation rate control”,
J. Math. Biol. 73 (2016), 1491–1524, “Monotonicity of fitness and distance”,
https://doi.org/10.1007/s00285-016-0995-3; derived here from the pointwise order. -/
theorem FitnessOrderedOnBall.sphereMeanFitness_eq [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ} {c a : Ω} {R : ℝ}
    (hf : FitnessOrderedOnBall f c R) (ha : a ∈ closedBall c R)
    (hμ : μ (sphere c (dist a c)) ≠ 0) : sphereMeanFitness μ f c a = f a := by
  unfold sphereMeanFitness
  apply (setAverage_congr_fun isClosed_sphere.measurableSet (g := fun _ ↦ f a) ?_).trans
    (setAverage_const hμ (measure_ne_top _ _) (f a))
  refine ae_of_all _ fun x hx ↦ ?_
  have he := mem_sphere.mp hx
  have hx' := mem_closedBall.mpr (he.le.trans (mem_closedBall.mp ha))
  exact le_antisymm (hf hx' ha he.ge) (hf ha hx' he.le)

/-- With a finite measure on a pseudometric space with measurable open sets, suppose real fitness
is ordered by distance on the closed ball of center `c` and radius `R`. For `a, b` in the ball
whose respective spheres have positive mass, if `b` is no farther from `c` than `a`, its sphere
has at least as great a mean fitness.

Sources: R. V. Belavkin et al., “Monotonicity of fitness landscapes and mutation rate control”,
J. Math. Biol. 73 (2016), 1491–1524, “Monotonicity of fitness and distance”,
https://doi.org/10.1007/s00285-016-0995-3; the positive-mass implication is derived here. -/
theorem FitnessOrderedOnBall.sphereMeanFitness_le [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ} {c a b : Ω} {R : ℝ}
    (hf : FitnessOrderedOnBall f c R) (ha : a ∈ closedBall c R) (hb : b ∈ closedBall c R)
    (hμa : μ (sphere c (dist a c)) ≠ 0) (hμb : μ (sphere c (dist b c)) ≠ 0)
    (hab : dist b c ≤ dist a c) : sphereMeanFitness μ f c a ≤ sphereMeanFitness μ f c b := by
  rw [hf.sphereMeanFitness_eq ha hμa, hf.sphereMeanFitness_eq hb hμb]
  exact hf ha hb hab

/-- Let `μ` be a finite measure on a measurable pseudometric space, `f` a measurable real fitness,
and `c, a` points. Suppose that on a set `s`, `f x ≤ f y` implies `dist y c ≤ dist x c`.
If the entire level of `f a` lies in `s` and has positive mass, its mean distance is `dist a c`.

Sources: R. V. Belavkin et al., “Monotonicity of fitness landscapes and mutation rate control”,
J. Math. Biol. 73 (2016), 1491–1524, “Monotonicity of fitness and distance”,
https://doi.org/10.1007/s00285-016-0995-3; derived here for levels in the order domain. -/
theorem levelMeanDistance_eq_of_order [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hf : Measurable f) (c a : Ω) {s : Set Ω}
    (horder : ∀ x ∈ s, ∀ y ∈ s, f x ≤ f y → dist y c ≤ dist x c)
    (hsub : {x | f x = f a} ⊆ s) (hμ : μ {x | f x = f a} ≠ 0) :
    levelMeanDistance μ f c a = dist a c := by
  unfold levelMeanDistance
  have hs : MeasurableSet {x | f x = f a} := hf (measurableSet_singleton (f a))
  apply (setAverage_congr_fun hs (g := fun _ ↦ dist a c) ?_).trans
    (setAverage_const hμ (measure_ne_top _ _) (dist a c))
  refine ae_of_all _ fun x (hx : f x = f a) ↦ ?_
  have ha := hsub (show a ∈ {y | f y = f a} from rfl)
  exact le_antisymm (horder a ha x (hsub hx) hx.ge) (horder x (hsub hx) a ha hx.le)

/-- Let `μ` be a measure on a measurable pseudometric space, `u` a sequence converging to `c`,
`f` a real fitness and `R > 0`. Assume the sphere means on the closed ball of radius `R` are
ordered by distance. At step `n`, compare `u n` with `u k`, drawing `k` using a probability law
`q n` on the natural numbers. If the probability that `u k` lies in the ball tends to one,
then so does the probability that `dist (u n) c ≤ dist (u k) c` implies the corresponding
sphere-mean order. Means use the totalized integral average, including on null spheres; the
order assumption is on those very means. No independence or uniform choice of index is needed.

Sources: R. V. Belavkin et al., “Monotonicity of fitness landscapes and mutation rate control”,
J. Math. Biol. 73 (2016), 1491–1524, “Monotonicity of fitness and distance”,
https://doi.org/10.1007/s00285-016-0995-3; the sampling-law implication is derived here. -/
theorem tendsto_sphereMeanFitness_order_probability [MeasurableSpace Ω] (μ : Measure Ω)
    {f : Ω → ℝ} {c : Ω} {R : ℝ} (hR : 0 < R)
    (havg : FitnessOrderedOnBall (sphereMeanFitness μ f c) c R)
    {u : ℕ → Ω} (hu : Tendsto u atTop (𝓝 c)) (q : ℕ → Measure ℕ) [∀ n, IsProbabilityMeasure (q n)]
    (hq : Tendsto (fun n ↦ q n {k | u k ∈ closedBall c R}) atTop (𝓝 1)) :
    Tendsto (fun n ↦ q n {k | dist (u n) c ≤ dist (u k) c →
      sphereMeanFitness μ f c (u k) ≤ sphereMeanFitness μ f c (u n)}) atTop (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hq tendsto_const_nhds
  · filter_upwards [hu (closedBall_mem_nhds c hR)] with n hn
    exact measure_mono fun k hk ↦ havg hk hn
  · exact Eventually.of_forall fun _ ↦ prob_le_one

end Domains.Biology.MolecularEvolution.FitnessLandscape
