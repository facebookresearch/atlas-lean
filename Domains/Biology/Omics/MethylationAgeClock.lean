/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Elastic-net methylation age clock

Horvath regresses transformed chronological age on an intercept and methylation beta values.
The age transformation is logarithmic up to adulthood (20 years for the human clock) and
linear thereafter. The logarithmic formula extends to ages strictly greater than `-1`;
its inverse can therefore return a prenatal age for a sufficiently low score. No meaning is
assigned to the totalized forward formula at or below `-1`.

The Gaussian elastic-net criterion below uses half the mean squared error and does not penalize
the intercept. It is the raw-scale criterion: slopes multiply unstandardized beta values and
are penalized in those units. In Additional file 2, Horvath calls `glmnet` with its default
`standardize = TRUE`: the penalty acts on slopes for standardized predictors, then coefficients
are returned on the original scale. Back-transformation preserves that model's predictions;
it does not in general give the minimizer of the raw-scale criterion at the same penalty weight.

The paper considers 21,369 CpGs common to two arrays with fewer than ten missing
values. It fixes the mixing parameter at `0.5`; cross-validation selects the penalty weight
`0.02255706` (reported as `0.0226` in the main text). The 353 nonzero fitted coefficients are
an empirical result, not a constraint on the optimization problem.

## References

* S. Horvath, “DNA methylation age of human tissues and cell types”, *Genome Biology* 14
  (2013), R115, Materials and methods and Additional file 2, “Explicit details on the definition
  of DNAm age”. <https://doi.org/10.1186/gb-2013-14-10-r115> (PMC4015143).
* J. Friedman, T. Hastie and R. Tibshirani, “Regularization Paths for Generalized Linear Models
  via Coordinate Descent”, *Journal of Statistical Software* 33 (2010), §2, equations (1)–(2).
  <https://doi.org/10.18637/jss.v033.i01>.
-/

@[expose] public section

open Set

namespace Domains.Biology.Omics.MethylationAgeClock

/-- Age at the change of calibration regime in Horvath's human clock, in years. -/
def humanAdultAge : ℝ := 20

/-- Transformed chronological age, extended from nonnegative ages to `t > -1`. -/
noncomputable def calibrate (adultAge t : ℝ) : ℝ :=
  if t ≤ adultAge then Real.log (t + 1) - Real.log (adultAge + 1)
  else (t - adultAge) / (adultAge + 1)

/-- Age in years corresponding to a real-valued fitted score. -/
noncomputable def uncalibrate (adultAge y : ℝ) : ℝ :=
  if y ≤ 0 then (adultAge + 1) * Real.exp y - 1 else (adultAge + 1) * y + adultAge

/-- Adulthood is the zero of the transformed age scale. -/
@[simp] theorem calibrate_self (a : ℝ) : calibrate a a = 0 := by simp [calibrate]

/-- The transformed lower endpoint for nonnegative ages. -/
theorem calibrate_zero {a : ℝ} (ha : 0 ≤ a) : calibrate a 0 = -Real.log (a + 1) := by
  simp [calibrate, ha]

/-- A zero score predicts the adult age. -/
@[simp] theorem uncalibrate_zero (a : ℝ) : uncalibrate a 0 = a := by simp [uncalibrate]

private theorem hasDerivAt_splice {f g : ℝ → ℝ} {a x l r : ℝ} (hl : HasDerivAt f l x)
    (hr : HasDerivAt g r x) (hv : f a = g a) (hd : x = a → l = r) :
    HasDerivAt (fun z => if z ≤ a then f z else g z) (if x ≤ a then l else r) x := by
  rcases lt_trichotomy x a with h | rfl | h
  · rw [ite_eq_left h.le]
    exact hl.congr_of_eventuallyEq ((gt_mem_nhds h).mono fun z hz => ite_eq_left hz.le)
  · simp only [le_refl, ite_true]
    have hleft : HasDerivWithinAt (fun z => if z ≤ x then f z else g z) l (Iic x) x :=
      hl.hasDerivWithinAt.congr (fun _ hz => ite_eq_left hz) (ite_eq_left le_rfl)
    rw [← hd rfl] at hr
    have hright : HasDerivWithinAt (fun z => if z ≤ x then f z else g z) l (Ioi x) x :=
      hr.hasDerivWithinAt.congr (fun _ (hz : x < _) => ite_eq_right hz.not_ge)
        ((ite_eq_left le_rfl).trans hv)
    simpa only [Iic_union_Ioi, hasDerivWithinAt_univ] using hleft.union hright
  · rw [ite_eq_right h.not_ge]
    exact hr.congr_of_eventuallyEq ((lt_mem_nhds h).mono fun z hz => ite_eq_right hz.not_ge)

/-- The reciprocal slope formula holds throughout the prenatal and postnatal domain,
including the join: both one-sided derivatives there are `1 / (adultAge + 1)`. -/
theorem hasDerivAt_calibrate {a t : ℝ} (ht : -1 < t) :
    HasDerivAt (calibrate a) (1 / (min t a + 1)) t := by
  have hl := (((hasDerivAt_id t).add_const 1).log (by dsimp; linarith)).sub_const
    (Real.log (a + 1))
  have hr := ((hasDerivAt_id t).sub_const a).div_const (a + 1)
  have h := hasDerivAt_splice (a := a) hl hr (by simp) (by rintro rfl; rfl)
  unfold calibrate
  by_cases hta : t ≤ a
  · simpa [hta, min_eq_left hta] using h
  · simpa [hta, min_eq_right (le_of_not_ge hta)] using h

/-- The inverse slope is exponential up to a score of zero, and constant afterwards. -/
theorem hasDerivAt_uncalibrate (a y : ℝ) :
    HasDerivAt (uncalibrate a) ((a + 1) * Real.exp (min y 0)) y := by
  have hl := ((Real.hasDerivAt_exp y).const_mul (a + 1)).sub_const 1
  have hr := ((hasDerivAt_id y).const_mul (a + 1)).add_const a
  have h := hasDerivAt_splice (a := 0) hl hr (by simp) (by rintro rfl; simp)
  unfold uncalibrate
  by_cases hy : y ≤ 0
  · simpa [hy, min_eq_left hy] using h
  · simpa [hy, min_eq_right (le_of_not_ge hy)] using h

/-- The calibration has continuous first derivative on its entire natural domain. -/
theorem contDiffOn_calibrate {a : ℝ} (ha : 0 < a) :
    ContDiffOn ℝ 1 (calibrate a) (Ioi (-1)) := by
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ioi _)]
  refine ⟨fun t ht => (hasDerivAt_calibrate ht).differentiableAt.differentiableWithinAt, ?_⟩
  have h : ContinuousOn (fun t : ℝ => 1 / (min t a + 1)) (Ioi (-1)) :=
    continuousOn_const.div ((continuous_id.min continuous_const).add continuous_const).continuousOn
      (fun t (ht : -1 < t) => ne_of_gt (by have := lt_min ht (show -1 < a by linarith); linarith))
  exact h.congr fun t ht => (hasDerivAt_calibrate ht).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Ioi _ t ht)

/-- The inverse calibration is continuously differentiable on the whole score line. -/
theorem contDiff_uncalibrate (a : ℝ) : ContDiff ℝ 1 (uncalibrate a) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun y => (hasDerivAt_uncalibrate a y).differentiableAt, ?_⟩
  simp_rw [funext fun y => (hasDerivAt_uncalibrate a y).deriv]
  exact continuous_const.mul (Real.continuous_exp.comp (continuous_id.min continuous_const))

/-- Every score has strictly positive inverse derivative. -/
theorem deriv_uncalibrate_pos {a : ℝ} (ha : 0 < a) (y : ℝ) : 0 < deriv (uncalibrate a) y := by
  rw [(hasDerivAt_uncalibrate a y).deriv]
  positivity

/-- Larger fitted scores predict strictly larger ages. -/
theorem strictMono_uncalibrate {a : ℝ} (ha : 0 < a) : StrictMono (uncalibrate a) :=
  strictMono_of_deriv_pos (deriv_uncalibrate_pos ha)

/-- The forward slope is positive at every age strictly greater than `-1`. -/
theorem strictMonoOn_calibrate {a : ℝ} (ha : 0 < a) : StrictMonoOn (calibrate a) (Ioi (-1)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _) (contDiffOn_calibrate ha).continuousOn
  intro t ht
  have h : -1 < t := interior_subset ht
  rw [(hasDerivAt_calibrate h).deriv]
  exact one_div_pos.mpr (by have := lt_min h (show -1 < a by linarith); linarith)

/-- On the nonnegative training domain the calibration is continuous, including at birth. -/
theorem continuousOn_calibrate_nonneg {a : ℝ} (ha : 0 < a) :
    ContinuousOn (calibrate a) (Ici 0) :=
  (contDiffOn_calibrate ha).continuousOn.mono fun _ (ht : 0 ≤ _) => lt_of_lt_of_le (by norm_num) ht

/-- Even an arbitrarily low score predicts an age strictly above `-1` year. -/
theorem neg_one_lt_uncalibrate {a : ℝ} (ha : 0 < a) (y : ℝ) : -1 < uncalibrate a y := by
  unfold uncalibrate
  split_ifs with hy
  · linarith [mul_pos (show 0 < a + 1 by linarith) (Real.exp_pos y)]
  · have := mul_pos (show 0 < a + 1 by linarith) (lt_of_not_ge hy)
    linarith

/-- Applying the forward calibration to any inverse prediction returns its real score. -/
theorem calibrate_uncalibrate {a : ℝ} (ha : 0 < a) (y : ℝ) :
    calibrate a (uncalibrate a y) = y := by
  have hp : 0 < a + 1 := by linarith
  by_cases hy : y ≤ 0
  · have h := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr hy) hp.le
    have hh : (a + 1) * Real.exp y - 1 ≤ a := by linarith
    simp [uncalibrate, calibrate, hy, hh, Real.log_mul hp.ne' (Real.exp_pos _).ne']
  · have h := mul_pos hp (lt_of_not_ge hy)
    have hh : ¬ (a + 1) * y + a ≤ a := by linarith
    simp [uncalibrate, calibrate, hy, hh, hp.ne']

/-- Inverting a calibrated age recovers the exact age, including prenatal ages. -/
theorem uncalibrate_calibrate {a t : ℝ} (ha : 0 < a) (ht : -1 < t) :
    uncalibrate a (calibrate a t) = t :=
  (strictMonoOn_calibrate ha).injOn (neg_one_lt_uncalibrate ha _) ht (calibrate_uncalibrate ha _)

/-- The extended age domain corresponds bijectively to all real-valued scores. -/
theorem bijOn_calibrate {a : ℝ} (ha : 0 < a) : BijOn (calibrate a) (Ioi (-1)) univ :=
  ⟨fun _ _ => trivial, (strictMonoOn_calibrate ha).injOn,
    fun y _ => ⟨uncalibrate a y, neg_one_lt_uncalibrate ha y, calibrate_uncalibrate ha y⟩⟩

/-- The nonnegative age domain corresponds exactly to scores at or above the birth score. -/
theorem bijOn_calibrate_nonneg {a : ℝ} (ha : 0 < a) :
    BijOn (calibrate a) (Ici 0) (Ici (-Real.log (a + 1))) := by
  have hz : (0 : ℝ) ∈ Ioi (-1 : ℝ) := by norm_num
  have hsub : Ici (0 : ℝ) ⊆ Ioi (-1) := fun _ ht => lt_of_lt_of_le hz ht
  rw [← calibrate_zero ha.le]
  refine ⟨fun t ht => (strictMonoOn_calibrate ha).monotoneOn hz (hsub ht) ht,
    (strictMonoOn_calibrate ha).injOn.mono hsub, fun y hy => ?_⟩
  refine ⟨uncalibrate a y, ?_, calibrate_uncalibrate ha _⟩
  exact ((strictMonoOn_calibrate ha).le_iff_le hz (neg_one_lt_uncalibrate ha y)).mp
    ((calibrate_uncalibrate ha y).symm ▸ hy)

/-- The decrease of the forward slope during development makes the calibration concave. -/
theorem concaveOn_calibrate {a : ℝ} (ha : 0 < a) : ConcaveOn ℝ (Ioi (-1)) (calibrate a) := by
  apply AntitoneOn.concaveOn_of_deriv (convex_Ioi _) (contDiffOn_calibrate ha).continuousOn
  · intro t ht
    exact (hasDerivAt_calibrate (interior_subset ht)).differentiableAt.differentiableWithinAt
  intro s hs t ht hst
  have hs' : -1 < s := interior_subset hs
  rw [(hasDerivAt_calibrate hs').deriv, (hasDerivAt_calibrate (interior_subset ht)).deriv]
  apply one_div_le_one_div_of_le _ (add_le_add_left (min_le_min_right a hst) 1)
  have := lt_min hs' (show -1 < a by linarith)
  linarith

/-- The inverse calibration is convex; its slope increases up to adulthood. -/
theorem convexOn_uncalibrate {a : ℝ} (ha : 0 < a) : ConvexOn ℝ univ (uncalibrate a) := by
  apply MonotoneOn.convexOn_of_deriv convex_univ (contDiff_uncalibrate a).continuous.continuousOn
  · exact fun t _ => (hasDerivAt_uncalibrate a t).differentiableAt.differentiableWithinAt
  intro s _ t _ hst
  rw [(hasDerivAt_uncalibrate a s).deriv, (hasDerivAt_uncalibrate a t).deriv]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (min_le_min_right 0 hst)) (by linarith)

/-- A fitted score gives a prenatal age exactly when it is below the score at birth. -/
theorem uncalibrate_neg_iff {a y : ℝ} (ha : 0 < a) :
    uncalibrate a y < 0 ↔ y < -Real.log (a + 1) := by
  have h := (strictMono_uncalibrate ha).lt_iff_lt (a := y) (b := calibrate a 0)
  rwa [uncalibrate_calibrate ha (by norm_num), calibrate_zero ha.le] at h

/-! ## Regression on the calibrated age scale -/

/-- The intercept plus the CpG-weighted sum for one methylation profile. -/
noncomputable def linearScore {P : ℕ} (θ : ℝ × (Fin P → ℝ)) (x : Fin P → ℝ) : ℝ :=
  θ.1 + ∑ j, θ.2 j * x j

/-- The elastic-net penalty on the slopes only: half the squared Euclidean norm mixed
with the sum of absolute values. -/
noncomputable def elasticNetPenalty {P : ℕ} (α : ℝ) (b : Fin P → ℝ) : ℝ :=
  ((1 - α) / 2) * ∑ j, (b j) ^ 2 + α * ∑ j, |b j|

/-- Raw-scale Gaussian elastic-net criterion for transformed responses `y`, unpenalized intercept
`θ.1`, penalty weight `lam`, and mixing parameter `α` (`0 < N` for training). The design `X` is
used without standardization. This differs in general from Horvath's default `glmnet` fit, which
penalizes standardized slopes and returns coefficients on the original scale. -/
noncomputable def elasticNetObjective {N P : ℕ} (X : Fin N → Fin P → ℝ) (y : Fin N → ℝ)
    (lam α : ℝ) (θ : ℝ × (Fin P → ℝ)) : ℝ :=
  (1 / (2 * N)) * ∑ i, (y i - linearScore θ (X i)) ^ 2 +
    lam * elasticNetPenalty α θ.2

/-- A clock fit minimizes the raw-scale criterion with `yᵢ = F(tᵢ)` for a nonempty cohort at
nonnegative ages and admissible parameters. Its beta values in `[0,1]` are not standardized;
it need not be the back-transformed fit of Horvath's `glmnet` call. -/
def IsClockFit {N P : ℕ} (a lam α : ℝ) (X : Fin N → Fin P → Icc (0 : ℝ) 1)
    (age : Fin N → Ici (0 : ℝ)) (θ : ℝ × (Fin P → ℝ)) : Prop :=
  0 < N ∧ 0 < a ∧ 0 < lam ∧ α ∈ Icc (0 : ℝ) 1 ∧
    IsMinOn (elasticNetObjective (fun i j => (X i j : ℝ)) (fun i => calibrate a (age i)) lam α)
      univ θ

/-- Back-transforming the intercept and CpG-weighted score predicts age in years. -/
noncomputable def dnamAge {P : ℕ} (a : ℝ) (θ : ℝ × (Fin P → ℝ)) (x : Fin P → ℝ) : ℝ :=
  uncalibrate a (linearScore θ x)

/-- A predicted DNAm age always lies in the natural domain, but need not be nonnegative. -/
theorem neg_one_lt_dnamAge {P : ℕ} {a : ℝ} (ha : 0 < a) (θ : ℝ × (Fin P → ℝ))
    (x : Fin P → ℝ) : -1 < dnamAge a θ x := neg_one_lt_uncalibrate ha _

/-- Age acceleration is the signed difference from chronological age in years, not a residual
on the transformed scale or a residual from a second fitted model. -/
noncomputable def ageAcceleration {P : ℕ} (a : ℝ) (θ : ℝ × (Fin P → ℝ))
    (x : Fin P → ℝ) (t : ℝ) : ℝ := dnamAge a θ x - t

private theorem linearScore_mix {P : ℕ} (p q : ℝ × (Fin P → ℝ)) (x : Fin P → ℝ) (u v : ℝ) :
    linearScore (u • p + v • q) x = u * linearScore p x + v * linearScore q x := by
  change u * p.1 + v * q.1 + ∑ j, (u * p.2 j + v * q.2 j) * x j = _
  simp only [linearScore, add_mul, mul_add, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
  ring

private theorem squares_mix {n : ℕ} (f g : Fin n → ℝ) {u v : ℝ} (huv : u + v = 1) :
    ∑ i, (u * f i + v * g i) ^ 2 = u * ∑ i, (f i) ^ 2 + v * ∑ i, (g i) ^ 2 -
      u * v * ∑ i, (f i - g i) ^ 2 := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [show v = 1 - u by linarith]
  ring

private theorem abs_mix {n : ℕ} (f g : Fin n → ℝ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∑ i, |u * f i + v * g i| ≤ u * ∑ i, |f i| + v * ∑ i, |g i| := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simpa only [abs_mul, abs_of_nonneg hu, abs_of_nonneg hv] using abs_add_le (u * f i) (v * g i)

private noncomputable def curvature {N P : ℕ} (X : Fin N → Fin P → ℝ) (lam α : ℝ)
    (p q : ℝ × (Fin P → ℝ)) : ℝ :=
  (1 / (2 * N)) * ∑ i, (linearScore p (X i) - linearScore q (X i)) ^ 2 +
    lam * ((1 - α) / 2) * ∑ j, (p.2 j - q.2 j) ^ 2

private theorem objective_gap {N P : ℕ} (X : Fin N → Fin P → ℝ) (y : Fin N → ℝ)
    {lam α u v : ℝ} (hl : 0 ≤ lam) (hα : 0 ≤ α) (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1)
    (p q : ℝ × (Fin P → ℝ)) :
    elasticNetObjective X y lam α (u • p + v • q) + u * v * curvature X lam α p q ≤
      u * elasticNetObjective X y lam α p + v * elasticNetObjective X y lam α q := by
  let r (θ : ℝ × (Fin P → ℝ)) (i : Fin N) := y i - linearScore θ (X i)
  have hr (i : Fin N) : r (u • p + v • q) i = u * r p i + v * r q i := by
    dsimp [r]; rw [linearScore_mix]; linear_combination -(y i) * huv
  have hd (i : Fin N) : (r p i - r q i) ^ 2 = (linearScore p (X i) - linearScore q (X i)) ^ 2 := by
    dsimp [r]; ring
  unfold elasticNetObjective elasticNetPenalty curvature
  change (1 / (2 * N)) * ∑ i, r (u • p + v • q) i ^ 2 +
    lam * (((1 - α) / 2) * ∑ j, (u * p.2 j + v * q.2 j) ^ 2 +
      α * ∑ j, |u * p.2 j + v * q.2 j|) + _ ≤ _
  simp_rw [hr]
  rw [squares_mix (r p) (r q) huv, squares_mix p.2 q.2 huv]
  simp_rw [hd]
  dsimp [r]
  linarith only [mul_le_mul_of_nonneg_left (abs_mix p.2 q.2 hu hv) (mul_nonneg hl hα)]

private theorem curvature_nonneg {N P : ℕ} (X : Fin N → Fin P → ℝ) {lam α : ℝ}
    (hl : 0 ≤ lam) (hα : α ≤ 1) (p q : ℝ × (Fin P → ℝ)) : 0 ≤ curvature X lam α p q := by
  unfold curvature
  have : 0 ≤ 1 - α := sub_nonneg.mpr hα
  positivity

private theorem curvature_pos {N P : ℕ} (hN : 0 < N) (X : Fin N → Fin P → ℝ) {lam α : ℝ}
    (hl : 0 < lam) (hα : α < 1) (p q : ℝ × (Fin P → ℝ)) (hpq : p ≠ q) :
    0 < curvature X lam α p q := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hα' : 0 < 1 - α := sub_pos.mpr hα
  unfold curvature
  by_cases h : p.2 = q.2
  · have hi : p.1 ≠ q.1 := fun hh => hpq (Prod.ext hh h)
    have hs (i : Fin N) : linearScore p (X i) - linearScore q (X i) = p.1 - q.1 := by
      simp [linearScore, h]
    have hpos : 0 < ∑ i, (linearScore p (X i) - linearScore q (X i)) ^ 2 :=
      Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨⟨0, hN⟩, Finset.mem_univ _, by
        rw [hs]; exact sq_pos_of_ne_zero (sub_ne_zero.mpr hi)⟩
    exact add_pos_of_pos_of_nonneg (mul_pos (by positivity) hpos) (by positivity)
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    have hpos : 0 < ∑ i, (p.2 i - q.2 i) ^ 2 := Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨j, Finset.mem_univ _, sq_pos_of_ne_zero (sub_ne_zero.mpr hj)⟩
    exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos (by positivity) hpos)

/-- The Gaussian elastic-net objective is jointly convex in the intercept and coefficients,
including the ridge and lasso endpoints. -/
theorem convexOn_elasticNetObjective {N P : ℕ} (X : Fin N → Fin P → ℝ) (y : Fin N → ℝ)
    {lam α : ℝ} (hl : 0 ≤ lam) (hα : α ∈ Icc (0 : ℝ) 1) :
    ConvexOn ℝ univ (elasticNetObjective X y lam α) := by
  refine ⟨convex_univ, fun p _ q _ u v hu hv huv => ?_⟩
  exact (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hu hv)
    (curvature_nonneg X hl hα.2 p q))).trans (objective_gap X y hl hα.1 hu hv huv p q)

/-- With at least one observation and a positive ridge component, strict convexity holds
jointly, without a rank condition on the methylation design. -/
theorem strictConvexOn_elasticNetObjective {N P : ℕ} (hN : 0 < N) (X : Fin N → Fin P → ℝ)
    (y : Fin N → ℝ) {lam α : ℝ} (hl : 0 < lam) (hα : α ∈ Ico (0 : ℝ) 1) :
    StrictConvexOn ℝ univ (elasticNetObjective X y lam α) := by
  refine ⟨convex_univ, fun p _ q _ hpq u v hu hv huv => ?_⟩
  have hgap := mul_pos (mul_pos hu hv) (curvature_pos hN X hl hα.2 p q hpq)
  exact (lt_add_of_pos_right _ hgap).trans_le (objective_gap X y hl.le hα.1 hu.le hv.le huv p q)

/-- Any two minimizing clocks for the same training data have the same intercept and
coefficients if the ridge component is positive and the training set is nonempty. -/
theorem IsClockFit.unique {N P : ℕ} {a lam α : ℝ} {X : Fin N → Fin P → Icc (0 : ℝ) 1}
    {age : Fin N → Ici (0 : ℝ)} {p q : ℝ × (Fin P → ℝ)} (hp : IsClockFit a lam α X age p)
    (hq : IsClockFit a lam α X age q) (hα : α < 1) : p = q := by
  obtain ⟨hN, _, hl, hα₀, hmin⟩ := hp
  exact (strictConvexOn_elasticNetObjective hN _ _ hl ⟨hα₀.1, hα⟩).eq_of_isMinOn
    hmin hq.2.2.2.2 trivial trivial

private theorem sublevel_sq_bounds {N P : ℕ} (X : Fin N → Fin P → ℝ) (y : Fin N → ℝ)
    {lam α C : ℝ} (hl : 0 < lam) (hα : α ∈ Ico (0 : ℝ) 1) {θ : ℝ × (Fin P → ℝ)}
    (hθ : elasticNetObjective X y lam α θ ≤ C) :
    (1 / (2 * N)) * ∑ i, (y i - linearScore θ (X i)) ^ 2 ≤ C ∧
      (lam * ((1 - α) / 2)) * ∑ j, θ.2 j ^ 2 ≤ C := by
  have hR : 0 ≤ (1 / (2 * (N : ℝ))) * ∑ i, (y i - linearScore θ (X i)) ^ 2 := by positivity
  have hmix : 0 < 1 - α := sub_pos.mpr hα.2
  have hB : 0 ≤ (lam * ((1 - α) / 2)) * ∑ j, θ.2 j ^ 2 := by positivity
  have hL : 0 ≤ lam * α * ∑ j, |θ.2 j| := mul_nonneg (mul_nonneg hl.le hα.1) (by positivity)
  unfold elasticNetObjective elasticNetPenalty at hθ
  constructor <;> linarith only [hθ, hR, hB, hL]

private theorem coord_abs_bound {K : ℕ} (v : Fin K → ℝ) {w C : ℝ} (hw : 0 < w)
    (hv : w * ∑ k, v k ^ 2 ≤ C) (k : Fin K) : |v k| ≤ Real.sqrt (C / w) := by
  have h := Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ k)
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt ((le_trans h) ((le_div_iff₀ hw).mpr _))
  simpa only [mul_comm w] using hv

private theorem intercept_abs_bound {P : ℕ} (θ : ℝ × (Fin P → ℝ)) (x : Fin P → ℝ)
    (y B R : ℝ) (hb : ∀ j, |θ.2 j| ≤ B) (hr : |y - linearScore θ x| ≤ R) :
    |θ.1| ≤ |y| + R + ∑ j, B * |x j| := by
  have hdot : |∑ j, θ.2 j * x j| ≤ ∑ j, B * |x j| :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hb j) (abs_nonneg _))
  calc
    |θ.1| = |(y - (y - linearScore θ x)) - ∑ j, θ.2 j * x j| := by
      congr 1; unfold linearScore; ring
    _ ≤ |y - (y - linearScore θ x)| + |∑ j, θ.2 j * x j| := abs_sub _ _
    _ ≤ (|y| + |y - linearScore θ x|) + ∑ j, B * |x j| := add_le_add (abs_sub _ _) hdot
    _ ≤ _ := by linarith

private theorem continuous_objective {N P : ℕ} (X : Fin N → Fin P → ℝ) (y : Fin N → ℝ)
    (lam α : ℝ) : Continuous (elasticNetObjective X y lam α) := by
  unfold elasticNetObjective elasticNetPenalty linearScore
  fun_prop

private theorem isCompact_objective_sublevel {N P : ℕ} (hN : 0 < N) (X : Fin N → Fin P → ℝ)
    (y : Fin N → ℝ) {lam α : ℝ} (hl : 0 < lam) (hα : α ∈ Ico (0 : ℝ) 1) (C : ℝ) :
    IsCompact {θ | elasticNetObjective X y lam α θ ≤ C} := by
  let i : Fin N := ⟨0, hN⟩
  let B := Real.sqrt (C / (lam * ((1 - α) / 2)))
  let R := Real.sqrt (C / (1 / (2 * (N : ℝ))))
  let A := |y i| + R + ∑ j, B * |X i j|
  have hbox : IsCompact (Icc (-A) A ×ˢ {b : Fin P → ℝ | ∀ j, b j ∈ Icc (-B) B}) :=
    isCompact_Icc.prod (isCompact_pi_infinite fun _ => isCompact_Icc)
  apply hbox.of_isClosed_subset (isClosed_le (continuous_objective X y lam α) continuous_const)
  intro θ hθ
  obtain ⟨hr, hb⟩ := sublevel_sq_bounds X y hl hα hθ
  have hmix : 0 < 1 - α := sub_pos.mpr hα.2
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hb' : ∀ j, |θ.2 j| ≤ B := coord_abs_bound θ.2 (by positivity) hb
  have hr' := coord_abs_bound (fun k => y k - linearScore θ (X k)) (by positivity) hr i
  exact ⟨abs_le.mp (intercept_abs_bound θ (X i) (y i) B R hb' hr'), fun j => abs_le.mp (hb' j)⟩

/-- For a nonempty cohort and a positive ridge component there exists exactly one raw-scale
clock fit, even with more sites than samples or identical CpG profiles. The ridge term bounds
all slopes on an objective sublevel, and one observed residual then bounds the intercept. -/
theorem existsUnique_isClockFit {N P : ℕ} (hN : 0 < N) {a lam α : ℝ} (ha : 0 < a)
    (hl : 0 < lam) (hα : α ∈ Ico (0 : ℝ) 1) (X : Fin N → Fin P → Icc (0 : ℝ) 1)
    (age : Fin N → Ici (0 : ℝ)) : ∃! θ, IsClockFit a lam α X age θ := by
  let x (i : Fin N) (j : Fin P) : ℝ := X i j
  let y (i : Fin N) := calibrate a (age i)
  let f := elasticNetObjective x y lam α
  let s := {θ | f θ ≤ f 0}
  have hs : IsCompact s := isCompact_objective_sublevel hN x y hl hα (f 0)
  have hz : 0 ∈ s := (le_rfl : f 0 ≤ f 0)
  obtain ⟨p, hp, hmin⟩ := hs.exists_isMinOn ⟨0, hz⟩ (continuous_objective x y lam α).continuousOn
  have hfit : IsClockFit a lam α X age p := by
    refine ⟨hN, ha, hl, ⟨hα.1, hα.2.le⟩, isMinOn_iff.mpr fun q _ => ?_⟩
    by_cases hq : q ∈ s
    · exact isMinOn_iff.mp hmin q hq
    · exact le_trans hp (le_of_not_ge hq)
  exact ⟨p, hfit, fun q hq => hq.unique hfit hα.2⟩

/-- With at least one CpG, a positive absolute-value component makes the penalty
nondifferentiable at the all-zero coefficient vector. -/
theorem not_differentiableAt_elasticNetPenalty {P : ℕ} (hP : 0 < P) {α : ℝ} (hα : 0 < α) :
    ¬ DifferentiableAt ℝ (elasticNetPenalty (P := P) α) 0 := by
  intro h
  let j : Fin P := ⟨0, hP⟩
  let line (s : ℝ) (k : Fin P) := if k = j then s else 0
  have hline : DifferentiableAt ℝ line 0 := differentiableAt_pi.mpr fun k => by
    by_cases hk : k = j <;> simp [line, hk]
  have h0 : line 0 = 0 := by ext; simp [line]
  have hc := (h0 ▸ h : DifferentiableAt ℝ (elasticNetPenalty α) (line 0)).comp 0 hline
  have heq : elasticNetPenalty α ∘ line = fun s => (1 - α) / 2 * s ^ 2 + α * |s| := by
    funext s
    simp [elasticNetPenalty, line, apply_ite, abs_zero]
  rw [heq] at hc
  have hquad : DifferentiableAt ℝ (fun s : ℝ => (1 - α) / 2 * s ^ 2) 0 := by fun_prop
  apply not_differentiableAt_abs_zero
  simpa [Pi.sub_def, hα.ne'] using (hc.sub hquad).div_const α

end Domains.Biology.Omics.MethylationAgeClock
