/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Two tests for probability averages near the identity

A continuous function on a compact metric space can be recovered uniformly from probability
averages if the mean distance traveled tends uniformly to zero. Testing every fixed continuous
function also forces this condition, by testing distances to a finite net. Testing the entire
unit ball at once is different: its error depends on the mass strictly off the diagonal, not
on how close that mass is to the diagonal. The measures need not vary continuously with the
point at which the function is to be recovered.
-/

open Set MeasureTheory Filter Metric
open scoped Topology

namespace MathlibExt.AveragingDiagonal

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X]

private lemma integ {g : X → ℝ} (hg : Continuous g) (μ : Measure X) [IsFiniteMeasure μ] :
    Integrable g μ := hg.integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma error_le (f : C(X, ℝ)) (x : X) (μ : Measure X) [IsProbabilityMeasure μ] :
    |(∫ y, f y ∂μ) - f x| ≤ ∫ y, |f y - f x| ∂μ := by
  have eq := integral_sub (integ f.continuous μ) (integrable_const (μ := μ) (f x))
  simpa only [integral_const, probReal_univ, one_smul] using
    (show |(∫ y, f y ∂μ) - ∫ _, f x ∂μ| ≤ _ by rw [← eq]; exact abs_integral_le_integral_abs)

/-- **Mean displacement detects uniform recovery of each fixed continuous function.**
On a compact metric space whose open sets are measurable, take a probability measure at each
point and index. Its averages converge uniformly to each continuous real test function iff
the mean distance from the base point tends to zero uniformly over base points. No regularity
of the family in the base point is assumed.

Source: proved here. -/
public theorem recovery_iff_mean_displacement (μ : ℕ → X → Measure X)
    [∀ n x, IsProbabilityMeasure (μ n x)] :
    (∀ f : C(X, ℝ), TendstoUniformly (fun n x ↦ ∫ y, f y ∂μ n x) f atTop) ↔
      (∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ x, (∫ y, dist y x ∂μ n x) < ε) := by
  constructor
  · intro H ε hε
    obtain ⟨s, hs, cover⟩ := totallyBounded_iff.mp (isCompact_univ (X := X)).totallyBounded
      (ε / 4) (by positivity)
    let d (z : X) : C(X, ℝ) := ⟨fun y ↦ dist y z, continuous_id.dist continuous_const⟩
    have good := hs.eventually_all.mpr fun z _ ↦
      Metric.tendstoUniformly_iff.mp (H (d z)) (ε / 4) (by positivity)
    filter_upwards [good] with n hn x
    obtain ⟨z, hz, hx⟩ := mem_iUnion₂.mp (cover (mem_univ x))
    have near : dist x z < ε / 4 := hx
    have test := hn z hz x; change dist (dist x z) (∫ y, dist y z ∂μ n x) < ε / 4 at test
    rw [Real.dist_eq, abs_sub_lt_iff] at test
    have comp := integral_mono (μ := μ n x) (integ (d x).continuous _)
      ((integ (d z).continuous _).add (integrable_const (dist x z)))
      (show ∀ y, dist y x ≤ dist y z + dist x z from fun y ↦ dist_triangle_right y x z)
    change (∫ y, dist y x ∂μ n x) ≤ ∫ y, dist y z + dist x z ∂μ n x at comp
    rw [integral_add (f := fun y ↦ dist y z) (g := fun _ ↦ dist x z)
      (integ (d z).continuous _) (integrable_const _), integral_const,
      probReal_univ, one_smul] at comp
    linarith [test.2]
  · intro H f; apply Metric.tendstoUniformly_iff.mpr; intro ε hε
    obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε / 2) (by positivity)
    let L := (2 * ‖f‖ + 1) / δ
    have hL : 0 < L := div_pos (by linarith [norm_nonneg f]) hδ
    filter_upwards [H (ε / (2 * L)) (by positivity)] with n hn x
    have major (y : X) : |f y - f x| ≤ ε / 2 + L * dist y x := by
      by_cases h : dist y x < δ
      · have a := hmod h; rw [Real.dist_eq] at a
        linarith [mul_nonneg hL.le (dist_nonneg (x := y) (y := x))]
      · have b := mul_le_mul_of_nonneg_left (le_of_not_gt h) hL.le
        have eq : L * δ = 2 * ‖f‖ + 1 := div_mul_cancel₀ _ hδ.ne'
        have tri := norm_sub_le (f y) (f x); rw [Real.norm_eq_abs] at tri
        linarith [f.norm_coe_le_norm y, f.norm_coe_le_norm x]
    have idist := integ (μ := μ n x) (continuous_id.dist (continuous_const (y := x)))
    have comp := integral_mono (μ := μ n x) (integ (f.continuous.sub continuous_const).abs _)
      ((integrable_const (ε / 2)).add (idist.const_mul L)) major
    change (∫ y, |f y - f x| ∂μ n x) ≤ ∫ y, ε / 2 + L * dist y x ∂μ n x at comp
    rw [integral_add (f := fun _ ↦ ε / 2) (g := fun y ↦ L * dist y x)
      (integrable_const _) (idist.const_mul L), integral_const_mul,
      integral_const, probReal_univ, one_smul] at comp
    have small := (lt_div_iff₀ (by positivity : 0 < 2 * L)).mp (hn x)
    rw [Real.dist_eq, abs_sub_comm]; linarith [error_le f x (μ n x)]

/-- **The sharp unit-ball error of a probability average is twice its off-point mass.**
Let $\mu$ be a probability measure on a compact metric space $X$ whose open sets are measurable.
For $x\in X$, a real number $c$ bounds $|\int f\,d\mu-f(x)|$ for every continuous real function
of uniform norm at most one exactly when $c\ge 2\mu(X\setminus\{x\})$.

Source: proved here. -/
public theorem unit_ball_bound_iff (μ : Measure X) [IsProbabilityMeasure μ] (x : X) (c : ℝ) :
    (∀ f : C(X, ℝ), ‖f‖ ≤ 1 → |(∫ y, f y ∂μ) - f x| ≤ c) ↔ 2 * μ.real {x}ᶜ ≤ c := by
  let s : Set X := {x}ᶜ
  have ms : MeasurableSet s := (measurableSet_singleton x).compl
  let g := s.indicator (fun _ : X ↦ (2 : ℝ))
  have ig : Integrable g μ := (integrable_const _).indicator ms
  have val : (∫ y, g y ∂μ) = 2 * μ.real {x}ᶜ := by
    simp [g, integral_indicator ms, smul_eq_mul, s, mul_comm]
  constructor
  · intro H
    let p (n : ℕ) (y : X) := min 2 ((n : ℝ) * dist y x)
    have pc (n : ℕ) : Continuous (p n) := continuous_const.min
      (continuous_const.mul (continuous_id.dist continuous_const))
    have pnn (n : ℕ) (y : X) : 0 ≤ p n y := le_min (by norm_num) (by positivity)
    have pbd (n : ℕ) (y : X) : p n y ≤ 2 := min_le_left ..
    have lim : Tendsto (fun n ↦ ∫ y, p n y ∂μ) atTop (𝓝 (∫ y, g y ∂μ)) := by
      apply tendsto_integral_of_dominated_convergence (fun _ ↦ 2)
        (fun n ↦ (pc n).aestronglyMeasurable) (integrable_const _)
        (fun n ↦ Eventually.of_forall fun y ↦ by
          rw [Real.norm_of_nonneg (pnn n y)]; exact pbd n y)
      apply Eventually.of_forall; intro y; by_cases h : y = x
      · subst y; simp [p, g, s]
      · have hi : Tendsto (fun n : ℕ ↦ (n : ℝ) * dist y x) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_mul_const (dist_pos.mpr h)
        apply EventuallyEq.tendsto; filter_upwards [hi.eventually_ge_atTop 2] with n hn
        simp [p, min_eq_left hn, g, s, h]
    rw [← val]; apply le_of_tendsto lim; apply Eventually.of_forall; intro n
    let f : C(X, ℝ) := ⟨fun y ↦ p n y - 1, (pc n).sub continuous_const⟩
    have ball : ‖f‖ ≤ 1 := by
      apply (f.norm_le zero_le_one).mpr; intro y; change |p n y - 1| ≤ 1
      exact abs_le.mpr ⟨by linarith [pnn n y], by linarith [pbd n y]⟩
    have hb := H f ball
    change |(∫ y, p n y - 1 ∂μ) - (p n x - 1)| ≤ c at hb
    rw [integral_sub (integ (pc n) _) (integrable_const _), integral_const, probReal_univ,
      one_smul, show p n x = 0 by simp [p], sub_sub_sub_cancel_right] at hb
    exact (le_abs_self _).trans (by simpa using hb)
  · intro hc f hf
    have comp := integral_mono (μ := μ) (integ (f.continuous.sub continuous_const).abs _) ig
      (show ∀ y, |f y - f x| ≤ g y by
        intro y; by_cases h : y = x
        · subst y; simp [g,s]
        · have t := norm_sub_le (f y) (f x)
          rw [Real.norm_eq_abs (f y - f x)] at t
          simpa [g, s, h] using
            (show |f y - f x| ≤ 2 by linarith [f.norm_coe_le_norm y, f.norm_coe_le_norm x]))
    exact (error_le f x μ).trans (comp.trans (val.le.trans hc))

/-- **Uniform recovery on the whole continuous unit ball detects diagonal atoms.**
On a compact metric space whose open sets are measurable, let probability measures be indexed by
time and base point. Averaging recovers all real continuous tests of norm at most one uniformly
in both point and test if and
only if the mass outside the base point tends uniformly to zero. No continuity of the family
of measures in the base point is required.

Source: proved here. -/
public theorem unit_ball_recovery_iff (μ : ℕ → X → Measure X)
    [∀ n x, IsProbabilityMeasure (μ n x)] :
    (∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ x, ∀ f : C(X, ℝ), ‖f‖ ≤ 1 →
      |(∫ y, f y ∂μ n x) - f x| ≤ ε) ↔
    (∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ x, (μ n x).real {x}ᶜ ≤ ε) := by
  constructor
  · intro H ε hε; filter_upwards [H (2 * ε) (by positivity)] with n hn x
    linarith [((unit_ball_bound_iff _ x _).mp (hn x))]
  · intro H ε hε; filter_upwards [H (ε / 2) (by positivity)] with n hn x
    apply (unit_ball_bound_iff _ x _).mpr; linarith [hn x]

end MathlibExt.AveragingDiagonal
