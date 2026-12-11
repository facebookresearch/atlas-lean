/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Rescaled tests on expanding intervals

A bounded multiplier sampled near a continuity point tends to a constant when integrated
against a fixed integrable weight. Truncating to expanding windows does not change the limit.
At a discontinuity the sampled values may miss the value at the center entirely.
-/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace MeasureTheory

private lemma aemeasurable_affine_sample {f : ℝ → ℝ} (hf : AEMeasurable f volume) (a c : ℝ) :
    AEMeasurable (fun x : ℝ ↦ f (a + c * x)) volume := by
  by_cases hc : c = 0
  · simp [hc]
  · exact hf.comp_quasiMeasurePreserving ((quasiMeasurePreserving_add_left volume a).comp
      (Measure.quasiMeasurePreserving_smul volume hc))

/-- **Rescaling at a continuity point and truncating to expanding intervals.**
Let $g$ be real and Lebesgue integrable on $\mathbb R$. Suppose $f$ is a bounded
Lebesgue-measurable real function continuous at $a$. If $r_n\to+\infty$ and $s_n\to0$, then
$\int_{[-r_n,r_n]} f(a+s_n x)g(x)\,dx\to f(a)\int_{\mathbb R}g(x)\,dx$. Each integrand
is integrable on the line. The scales can be zero or negative.

Source: derived here for arbitrary centers, radii and scales. The case $a=1$, $r_n=n$ and
$s_n=1/n^2$ is posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*,
version 5.0, §7.5, Exercise 7.17, p. 65, https://bass.math.uconn.edu/. -/
theorem tendsto_expanding_integral_affine_sample {f g : ℝ → ℝ} (hg : Integrable g)
    (hf : AEMeasurable f volume) (hb : ∃ M : ℝ, ∀ x, |f x| ≤ M) {a : ℝ} (ha : ContinuousAt f a)
    {r s : ℕ → ℝ} (hr : Tendsto r atTop atTop) (hs : Tendsto s atTop (𝓝 0)) :
    (∀ n, Integrable (fun x : ℝ ↦ f (a + s n * x) * g x)) ∧
      Tendsto (fun n ↦ ∫ x in Icc (-r n) (r n), f (a + s n * x) * g x) atTop
        (𝓝 (f a * ∫ x, g x)) := by
  obtain ⟨M, hM⟩ := hb
  let J (n : ℕ) := Icc (-r n) (r n)
  let G (n : ℕ) (x : ℝ) := f (a + s n * x) * g x
  have hi (n : ℕ) : Integrable (G n) := hg.bdd_mul
    (aemeasurable_affine_sample hf a (s n)).aestronglyMeasurable (Eventually.of_forall fun _ ↦ hM _)
  refine ⟨hi, ?_⟩
  have ht := tendsto_integral_of_dominated_convergence (μ := volume)
    (F := fun n ↦ (J n).indicator (G n)) (f := fun x ↦ f a * g x) (fun x ↦ M * ‖g x‖)
    (fun n ↦ (hi n).1.indicator measurableSet_Icc) (hg.norm.const_mul _) ?_ ?_
  · simpa only [J, G, integral_indicator measurableSet_Icc, integral_const_mul] using ht
  · intro n
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ J n
    · rw [indicator_of_mem hx]
      exact (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _))
    · rw [indicator_of_notMem hx, norm_zero]
      exact mul_nonneg ((abs_nonneg _).trans (hM a)) (norm_nonneg _)
  · apply Eventually.of_forall
    intro x
    have hc : Tendsto (fun n ↦ a + s n * x) atTop (𝓝 a) := by
      simpa using (hs.mul_const x).const_add a
    apply ((ha.tendsto.comp hc).mul_const (g x)).congr'
    filter_upwards [hr.eventually_ge_atTop |x|] with n hn
    exact (indicator_of_mem (abs_le.mp hn : x ∈ J n) (G n)).symm

/-- **Limit of the expanding-interval integral sampled at one.**
For Lebesgue-integrable real $g$ on the line and bounded Lebesgue-measurable $f$ continuous
at $1$, the integrals of $f(1+x/n^2)g(x)$ over $[-n,n]$ tend to
$f(1)\int_{\mathbb R}g(x)\,dx$ as the positive integer $n$ tends to infinity.

Source: computing the limit is posed as an exercise in Richard F. Bass, *Real Analysis for
Graduate Students*, version 5.0, §7.5, Exercise 7.17, p. 65, https://bass.math.uconn.edu/.
The value of the limit is derived here. -/
theorem tendsto_integral_sample_at_one {f g : ℝ → ℝ} (hg : Integrable g)
    (hf : AEMeasurable f volume) (hb : ∃ M : ℝ, ∀ x, |f x| ≤ M) (ha : ContinuousAt f 1) :
    Tendsto (fun n : ℕ ↦ ∫ x in Icc (-(n : ℝ)) (n : ℝ), f (1 + x / (n : ℝ) ^ 2) * g x)
      atTop (𝓝 (f 1 * ∫ x, g x)) := by
  have ht := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ 2) atTop (𝓝 0) := by simpa using ht.pow 2
  simpa only [div_eq_mul_inv, inv_pow, mul_comm] using
    (tendsto_expanding_integral_affine_sample hg hf hb ha tendsto_natCast_atTop_atTop hs).2

/-- **A bounded measurable test can miss its sampled point value at every positive index.**
Set $f=\mathbf 1_{\{1\}}$ and $g=\mathbf 1_{[1,2]}$. The function $f$ is measurable and
bounded by one in absolute value, and $g$ is integrable. Then $f(1)\int g=1$, but for every
positive integer $n$ the integral of $f(1+x/n^2)g(x)$ on $[-n,n]$ is zero. The two sides thus
disagree in the limit if continuity at the center is dropped.

Source: derived here to test the continuity assumption in the problem posed as an exercise in
Richard F. Bass, *Real Analysis for Graduate Students*, version 5.0, §7.5, Exercise 7.17,
p. 65, https://bass.math.uconn.edu/. -/
theorem singleton_sample_integral_counterexample :
    let f := ({1} : Set ℝ).indicator (fun _ ↦ (1 : ℝ))
    let g := (Icc (1 : ℝ) 2).indicator (fun _ ↦ (1 : ℝ))
    Measurable f ∧ (∀ y, |f y| ≤ 1) ∧ Integrable g ∧
      (∀ n : ℕ, 0 < n → (∫ x in Icc (-(n : ℝ)) (n : ℝ), f (1 + x / (n : ℝ) ^ 2) * g x) = 0) ∧
      f 1 * (∫ x, g x) = 1 := by
  dsimp only
  refine ⟨measurable_const.indicator (measurableSet_singleton _), ?_,
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne),
    ?_, ?_⟩
  · intro y
    by_cases h : y ∈ ({1} : Set ℝ) <;> simp only [indicator_apply, h, ↓reduceIte] <;> norm_num
  · intro n hn
    apply integral_eq_zero_of_ae
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ Icc (1 : ℝ) 2
    · have hpos : 0 < x / (n : ℝ) ^ 2 := div_pos (zero_lt_one.trans_le hx.1) (by positivity)
      have hne : 1 + x / (n : ℝ) ^ 2 ∉ ({1} : Set ℝ) := by
        rw [mem_singleton_iff]
        linarith
      simp only [indicator_of_notMem hne, zero_mul, Pi.zero_apply]
    · simp only [indicator_of_notMem hx, mul_zero, Pi.zero_apply]
  · rw [indicator_of_mem (mem_singleton _), integral_indicator_const _ measurableSet_Icc,
      Real.volume_real_Icc]
    norm_num

end MeasureTheory
