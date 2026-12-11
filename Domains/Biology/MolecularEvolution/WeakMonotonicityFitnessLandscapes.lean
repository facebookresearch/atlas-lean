/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Comparing fitness and distance near a center

On a sphere of positive, finite mass where fitness is integrable, its conditional mean is the
integral against the normalized restriction to the sphere. The dual average conditions on a
fitness level. Pointwise fitness order on a ball forces fitness to be constant on each of its
spheres. Averaging on such a sphere therefore preserves the original score.

Appendix 3 instead averages fitness on differences of nested closed balls, and distance on
preimages of fitness intervals. The conditional Markov estimates below bound each mean, and
continuity controls the limit of the annular means as the outer radii shrink. An analogous
distance limit uses containment of the fitness bands' preimages in shrinking balls.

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

/-! ## Conditional means on annuli and fitness bands -/

open ProbabilityTheory

/-- In a pseudometric space, the shell centered at `c` with inner radius `r` and outer radius `R`
is the outer closed ball minus the inner closed ball: `r < dist x c ≤ R`. For successive radii
of a decreasing sequence this is the annulus between the two nested balls.

Sources: R. V. Belavkin et al., “Monotonicity of fitness landscapes and mutation rate control”,
J. Math. Biol. 73 (2016), Appendix 3, https://doi.org/10.1007/s00285-016-0995-3. -/
def distanceShell (c : Ω) (r R : ℝ) : Set Ω := closedBall c R \ closedBall c r

variable [MeasurableSpace Ω]

/-- For a measure `μ` on a measurable pseudometric space and real fitness `f`, average `f` on
`r < dist x c ≤ R`. On a measurable shell of positive, finite mass with integrable `f`, this is
the expectation under the normalized restriction of `μ` to that shell. The integral average is
zero on a null shell, on a shell of infinite mass, or if `f` is not integrable there.

Sources: R. V. Belavkin et al., “Monotonicity of fitness landscapes and mutation rate control”,
J. Math. Biol. 73 (2016), Appendix 3, https://doi.org/10.1007/s00285-016-0995-3. -/
noncomputable def annularMeanFitness (μ : Measure Ω) (f : Ω → ℝ) (c : Ω) (r R : ℝ) : ℝ :=
  ⨍ x in distanceShell c r R, f x ∂μ

/-- For a measure `μ` on a measurable pseudometric space and real fitness `f`, average distance
to `c` over `f ⁻¹' Y`. The fitness band `Y` may be any set, including an interval with either
endpoint convention. On a measurable preimage of positive, finite mass with integrable distance,
this is the conditional mean. The integral average is zero for null or infinite mass or
nonintegrable distance.

Sources: R. V. Belavkin et al., “Monotonicity of fitness landscapes and mutation rate control”,
J. Math. Biol. 73 (2016), Appendix 3, https://doi.org/10.1007/s00285-016-0995-3. -/
noncomputable def bandMeanDistance (μ : Measure Ω) (f : Ω → ℝ) (c : Ω) (Y : Set ℝ) : ℝ :=
  ⨍ x in f ⁻¹' Y, dist x c ∂μ

omit [PseudoMetricSpace Ω] in
private theorem cond_markov_le_setAverage {μ : Measure Ω} {s : Set Ω} (hs : MeasurableSet s)
    (hμ : μ s ≠ 0) {g : Ω → ℝ} (hg : IntegrableOn g s μ) (h₀ : ∀ x ∈ s, 0 ≤ g x) (t : ℝ) :
    t * (cond μ s).real {x | t ≤ g x} ≤ ⨍ x in s, g x ∂μ := by
  rw [setAverage_eq' μ g s]
  exact mul_meas_ge_le_integral_of_nonneg (μ := cond μ s) (ae_cond_of_forall_mem hs h₀)
    (hg.integrable.smul_measure (ENNReal.inv_ne_top.mpr hμ)) t

/-- On a pseudometric space with measurable open sets and a finite measure `μ`, suppose the
shell `S = {x | r < dist x c ≤ R}` has positive mass, `f` is integrable there, and its values
there lie in `(f c - ε, f c]`. For any real threshold `t`, the annular mean fitness deficit is
at least `t` times the conditional probability on `S` of a deficit at least `t`, and is strictly
less than `ε`.

Sources: R. V. Belavkin et al., “Monotonicity of fitness landscapes and mutation rate control”,
J. Math. Biol. 73 (2016), Appendix 3, forward Markov bound,
https://doi.org/10.1007/s00285-016-0995-3. -/
theorem annularMeanFitness_deficit_bounds [OpensMeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} {c : Ω} {r R ε : ℝ} (hμ : μ (distanceShell c r R) ≠ 0)
    (hf : IntegrableOn f (distanceShell c r R) μ)
    (hband : ∀ x ∈ distanceShell c r R, f x ∈ Ioc (f c - ε) (f c)) (t : ℝ) :
    t * (cond μ (distanceShell c r R)).real {x | t ≤ f c - f x} ≤
      f c - annularMeanFitness μ f c r R ∧ f c - annularMeanFitness μ f c r R < ε := by
  have hs : MeasurableSet (distanceShell c r R) :=
    isClosed_closedBall.measurableSet.diff isClosed_closedBall.measurableSet
  have hc : IntegrableOn (fun _ : Ω ↦ f c) (distanceShell c r R) μ := integrableOn_const
  have hm := cond_markov_le_setAverage hs hμ (g := (fun _ : Ω ↦ f c) - f) (hc.sub hf)
    (fun x hx ↦ sub_nonneg.mpr (hband x hx).2) t
  rw [setAverage_sub hc hf, setAverage_const hμ (measure_ne_top _ _) (f c)] at hm
  refine ⟨hm, ?_⟩
  obtain ⟨x, hx, hx'⟩ := exists_le_setAverage hμ (measure_ne_top _ _) hf
  change f x ≤ annularMeanFitness μ f c r R at hx'
  linarith [(hband x hx).1]

/-- On a pseudometric space with measurable open sets and a finite measure `μ`, let real fitness
`f` be measurable and continuous at `c`. For radii `δ n → 0`, suppose every annulus
`δ (n+1) < dist x c ≤ δ n` has positive mass. Its conditional mean fitness tends to `f c`.

Sources: R. V. Belavkin et al., “Monotonicity of fitness landscapes and mutation rate control”,
J. Math. Biol. 73 (2016), Appendix 3, https://doi.org/10.1007/s00285-016-0995-3;
this convergence of the individual annular means is derived here. -/
theorem tendsto_annularMeanFitness [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} {c : Ω} (hf : Measurable f) (hc : ContinuousAt f c) {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) (hμ : ∀ n, μ (distanceShell c (δ (n + 1)) (δ n)) ≠ 0) :
    Tendsto (fun n ↦ annularMeanFitness μ f c (δ (n + 1)) (δ n)) atTop (𝓝 (f c)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨ρ, hρ, hfc⟩ := Metric.continuousAt_iff.mp hc ε hε
  filter_upwards [hδ (gt_mem_nhds hρ)] with n hn
  let s := distanceShell c (δ (n + 1)) (δ n)
  have hs : MeasurableSet s :=
    isClosed_closedBall.measurableSet.diff isClosed_closedBall.measurableSet
  have near (x : Ω) (hx : x ∈ s) : |f x - f c| < ε :=
    hfc ((mem_closedBall.mp hx.1).trans_lt hn)
  have hi : IntegrableOn f s μ := by
    apply IntegrableOn.of_bound (measure_lt_top _ _) hf.aestronglyMeasurable (ε + |f c|)
    refine ae_restrict_of_forall_mem hs fun x hx ↦ ?_
    rw [Real.norm_eq_abs]
    calc |f x| = |(f x - f c) + f c| := by rw [sub_add_cancel]
         _ ≤ |f x - f c| + |f c| := abs_add_le ..
         _ ≤ ε + |f c| := add_le_add (near x hx).le le_rfl
  obtain ⟨x, hx, hlow⟩ := exists_le_setAverage (hμ n) (measure_ne_top _ _) hi
  obtain ⟨y, hy, hhigh⟩ := exists_setAverage_le (hμ n) (measure_ne_top _ _) hi
  change |(⨍ z in s, f z ∂μ) - f c| < ε
  rw [abs_lt]
  constructor
  · linarith [(abs_lt.mp (near x hx)).1]
  · linarith [(abs_lt.mp (near y hy)).2]

/-- On a pseudometric space with measurable open sets and a finite measure `μ`, suppose the
preimage `s` of a fitness band `Y` under `f` is measurable, has positive mass, and is contained
in the open ball of radius `R` about `c`. For any real `t` the mean distance on `s` is at least
`t` times the conditional probability on `s` of a distance at least `t`, and strictly below `R`.

Sources: R. V. Belavkin et al., “Monotonicity of fitness landscapes and mutation rate control”,
J. Math. Biol. 73 (2016), Appendix 3, reverse Markov bound,
https://doi.org/10.1007/s00285-016-0995-3. -/
theorem bandMeanDistance_bounds [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} {c : Ω} {R : ℝ} {Y : Set ℝ} (hs : MeasurableSet (f ⁻¹' Y))
    (hμ : μ (f ⁻¹' Y) ≠ 0) (hball : f ⁻¹' Y ⊆ ball c R) (t : ℝ) :
    t * (cond μ (f ⁻¹' Y)).real {x | t ≤ dist x c} ≤ bandMeanDistance μ f c Y ∧
      bandMeanDistance μ f c Y < R := by
  have hi : IntegrableOn (fun x ↦ dist x c) (f ⁻¹' Y) μ := by
    apply IntegrableOn.of_bound (measure_lt_top _ _)
      (continuous_id.dist continuous_const).measurable.aestronglyMeasurable R
    refine ae_restrict_of_forall_mem hs fun x hx ↦ ?_
    change ‖dist x c‖ ≤ R
    rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
    exact (mem_ball.mp (hball hx)).le
  obtain ⟨x, hx, hx'⟩ := exists_setAverage_le hμ (measure_ne_top _ _) hi
  exact ⟨cond_markov_le_setAverage hs hμ hi (fun _ _ ↦ dist_nonneg) t,
    hx'.trans_lt (mem_ball.mp (hball hx))⟩

/-- For a finite measure on a pseudometric space with measurable open sets, suppose the preimages
of fitness bands `Y n` under real fitness `f` are measurable and of positive mass. If each such
preimage lies in the open ball about `c` of radius `δ n` and `δ n → 0`, the conditional mean
distances to `c` tend to zero. The hypothesis is on preimages, not images of balls.

Sources: R. V. Belavkin et al., “Monotonicity of fitness landscapes and mutation rate control”,
J. Math. Biol. 73 (2016), Appendix 3, https://doi.org/10.1007/s00285-016-0995-3;
this convergence with explicit preimage containment is derived here. -/
theorem tendsto_bandMeanDistance [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} {c : Ω} {Y : ℕ → Set ℝ} {δ : ℕ → ℝ} (hs : ∀ n, MeasurableSet (f ⁻¹' Y n))
    (hμ : ∀ n, μ (f ⁻¹' Y n) ≠ 0) (hball : ∀ n, f ⁻¹' Y n ⊆ ball c (δ n))
    (hδ : Tendsto δ atTop (𝓝 0)) : Tendsto (fun n ↦ bandMeanDistance μ f c (Y n)) atTop (𝓝 0) := by
  have h n := bandMeanDistance_bounds (hs n) (hμ n) (hball n) 0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ
    (fun n ↦ by simpa only [zero_mul] using (h n).1) fun n ↦ (h n).2.le

end Domains.Biology.MolecularEvolution.FitnessLandscape
