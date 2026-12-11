/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# A rational weight selecting a zero set

Bernoulli's inequality bounds the ratio of the linear binomial approximation to the full
power by one. The ratio stays one at zero and tends to zero at every positive argument.
-/

public section

open Set Filter MeasureTheory Real
open scoped Topology

namespace MeasureTheory

private lemma weight_bounds {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    0 ≤ (1 + n * u) / (1 + u) ^ n ∧ (1 + n * u) / (1 + u) ^ n ≤ 1 := by
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (one_add_mul_le_pow (by linarith) n)⟩

private lemma weight_tendsto {u : ℝ} (hu : 0 < u) :
    Tendsto (fun n : ℕ ↦ (1 + n * u) / (1 + u) ^ n) atTop (𝓝 0) := by
  let r := (1 + u)⁻¹
  have hr : 0 < r := by dsimp [r]; positivity
  have h1 : r < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le h1).add
    ((tendsto_self_mul_const_pow_of_abs_lt_one (by rwa [abs_of_pos hr])).const_mul u)
  convert h using 1
  · funext n
    simp only [r, inv_pow, div_eq_mul_inv]; ring
  · simp

/-- **Binomial weights retain exactly the zero-set part of a dominated sequence in L¹.**
Let $q$ be a nonnegative measurable real function on a measure space. Suppose the real tests
$g_n$ are almost everywhere measurable and each $|g_n|$ is bounded almost everywhere by the
same integrable function. Multiplying $g_n$ by $(1+nq)/(1+q)^n$ differs in $L^1$ from its
restriction by the indicator of $\{q=0\}$ by a quantity tending to zero. The tests themselves
need not converge.

Source: derived here. A particular quadratic weight with logarithmic cosine tests is posed as
an exercise in Richard F. Bass, *Real Analysis for Graduate Students*, version 5.0, §7.5,
Exercise 7.15, p. 65, https://bass.math.uconn.edu/. -/
theorem binomial_ratio_zero_set_l1 {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {q : X → ℝ} (hq : Measurable q) (h0 : ∀ x, 0 ≤ q x) {g : ℕ → X → ℝ} {G : X → ℝ}
    (hg : ∀ n, AEMeasurable (g n) μ) (hG : Integrable G μ) (hb : ∀ n, ∀ᵐ x ∂μ, |g n x| ≤ G x) :
    Tendsto (fun n : ℕ ↦ ∫ x, |(1 + n * q x) / (1 + q x) ^ n * g n x -
      (q ⁻¹' {0}).indicator (g n) x| ∂μ) atTop (𝓝 0) := by
  let F (n : ℕ) (x : X) := |(1 + n * q x) / (1 + q x) ^ n * g n x -
    (q ⁻¹' {0}).indicator (g n) x|
  have hmeas (n : ℕ) : AEStronglyMeasurable (F n) μ := by
    have hm : Measurable (fun x ↦ (1 + n * q x) / (1 + q x) ^ n) := by fun_prop
    have hsub := (hm.aemeasurable.mul (hg n)).sub
      ((hg n).indicator (hq (measurableSet_singleton 0)))
    simpa only [F, Real.norm_eq_abs, Pi.sub_apply, Pi.mul_apply] using
      hsub.aestronglyMeasurable.norm
  have he (n : ℕ) (x : X) (hx : q x ≠ 0) : F n x = (1 + n * q x) / (1 + q x) ^ n * |g n x| := by
    simp [F, indicator_of_notMem (s := q ⁻¹' {0}) (a := x) hx, abs_mul,
      abs_of_nonneg (weight_bounds (h0 x) n).1]
  have hn (n : ℕ) (x : X) (hx : q x = 0) : F n x = 0 := by simp [F, hx]
  have H := tendsto_integral_of_dominated_convergence (μ := μ) (F := F) (f := fun _ ↦ (0 : ℝ))
    G hmeas hG (fun n ↦ ?_) ?_
  · simpa only [integral_zero] using H
  · filter_upwards [hb n] with x hx
    rw [Real.norm_of_nonneg (abs_nonneg _ : 0 ≤ F n x)]
    change F n x ≤ G x
    by_cases h : q x = 0
    · rw [hn n x h]; exact (abs_nonneg _).trans hx
    · rw [he n x h]
      exact (mul_le_of_le_one_left (abs_nonneg _) (weight_bounds (h0 x) n).2).trans hx
  · filter_upwards [ae_all_iff.mpr hb] with x hx
    by_cases h : q x = 0
    · simpa only [hn _ x h] using (tendsto_const_nhds (x := (0 : ℝ)) (f := atTop))
    · have ht := (weight_tendsto (lt_of_le_of_ne (h0 x) (Ne.symm h))).mul_const (G x)
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using ht)
      · exact fun _ ↦ abs_nonneg _
      · intro n
        change F n x ≤ (1 + n * q x) / (1 + q x) ^ n * G x
        rw [he n x h]
        exact mul_le_mul_of_nonneg_left (hx n) (weight_bounds (h0 x) n).1

/-- **A quadratic binomial ratio makes the logarithmic cosine integral tend to zero.**
For each positive integer $n$, integrate $(1+nx^2)(1+x^2)^{-n}\log(2+\cos(x/n))$ from zero
to one. The resulting real numbers converge to zero as $n$ tends to infinity.

Source: the limit is posed as an exercise in Richard F. Bass, *Real Analysis for Graduate
Students*, version 5.0, §7.5, Exercise 7.15, p. 65, https://bass.math.uconn.edu/. The value
is proved here. The entry headed Exercise 7.15 on p. 426 concerns the exponential integrand
from Exercise 7.16 instead. -/
theorem quadratic_binomial_ratio_log_cos_tendsto_zero :
    Tendsto (fun n : ℕ ↦ ∫ x in (0 : ℝ)..1, (1 + n * x ^ 2) / (1 + x ^ 2) ^ n *
      log (2 + cos (x / n))) atTop (𝓝 0) := by
  let g (n : ℕ) (x : ℝ) := log (2 + cos (x / n))
  have hg (n : ℕ) (x : ℝ) : 0 ≤ g n x ∧ g n x ≤ log 3 := by
    exact ⟨log_nonneg (by linarith [neg_one_le_cos (x / n)]),
      log_le_log (by linarith [neg_one_le_cos (x / n)]) (by linarith [cos_le_one (x / n)])⟩
  have H := binomial_ratio_zero_set_l1 (μ := volume.restrict (Ioc (0 : ℝ) 1))
    (q := fun x ↦ x ^ 2) (by fun_prop) (fun x ↦ sq_nonneg x) (g := g)
    (fun n ↦ by dsimp [g]; fun_prop) (integrableOn_const (C := log 3) (by simp [volume_Ioc]))
    (fun n ↦ Eventually.of_forall fun x ↦ by simpa [abs_of_nonneg (hg n x).1] using (hg n x).2)
  apply H.congr (fun n ↦ ?_)
  rw [intervalIntegral.integral_of_le zero_le_one]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  have hn : x ∉ (fun x : ℝ ↦ x ^ 2) ⁻¹' {0} := pow_ne_zero 2 hx.1.ne'
  dsimp only
  rw [indicator_of_notMem hn, sub_zero, abs_of_nonneg]
  exact mul_nonneg (weight_bounds (sq_nonneg x) n).1 (hg n x).1

end MeasureTheory
