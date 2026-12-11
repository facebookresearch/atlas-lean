/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Almost-everywhere finiteness for an inverse-power convolution

The kernel is integrable near the origin and bounded away from it. Its value at zero has no
effect on a Lebesgue integral. We express finiteness using an extended nonnegative integral,
not merely the value of a totalized real integral.
-/

public section

open MeasureTheory Set Filter Metric
open scoped ENNReal

namespace MeasureTheory

local notation "unitBox" => Set.Icc (-1 : ℝ) 1
local notation "K" => (fun a t : ℝ ↦ |t| ^ (-a))

private lemma integrable_truncated_kernel {a : ℝ} (ha : a < 1) :
    Integrable ((unitBox).indicator (K a)) := by
  apply (integrable_indicator_iff measurableSet_Icc).mpr
  have hB : IntegrableOn (K a) (ball 0 2) := by
    apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := a) (by simp) (by simpa using ha)
    · exact Eventually.of_forall fun t ↦ by
        simp only [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _), Real.norm_eq_abs,
          one_mul, le_refl]
    · exact (by fun_prop : Measurable (K a)).aestronglyMeasurable
  apply hB.mono_set
  intro t ht
  rw [mem_ball_zero_iff, Real.norm_eq_abs]
  exact (abs_le.mpr ht).trans_lt (by norm_num)

/-- **Inverse-power kernels yield absolutely integrable convolution sections almost everywhere.**
Let $0\le a<1$ and let $f$ be a real Lebesgue-integrable function on $\mathbb R$. For almost
every $x$, the function $t\mapsto f(x-t)|t|^{-a}$ is absolutely integrable on the line.
No sign assumption on $f$ is required.

Source: the nonnegative case with $0<a<1$ is posed as an exercise in Richard F. Bass,
*Real Analysis for Graduate Students*, version 5.0, §15.5, Exercise 15.20, p. 158,
https://bass.math.uconn.edu/. The hint on p. 444 splits the kernel into its integrable part
on $[-1,1]$ and its bounded part outside. The signed version and the case $a=0$ are derived here. -/
theorem ae_integrable_inverse_power_convolution {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    {f : ℝ → ℝ} (hf : Integrable f) :
    ∀ᵐ x : ℝ, Integrable (fun t : ℝ ↦ f (x - t) * |t| ^ (-a)) := by
  have hm : Measurable (K a) := by fun_prop
  have hnear := hf.ae_convolution_exists (ContinuousLinearMap.lsmul ℝ ℝ)
    (integrable_truncated_kernel ha')
  have hbound (t : ℝ) : ‖unitBoxᶜ.indicator (K a) t‖ ≤ 1 := by
    by_cases ht : t ∈ unitBox
    · simp [ht]
    · have hlarge : 1 ≤ |t| := le_of_lt (lt_of_not_ge fun h ↦ ht (abs_le.mp h))
      rw [indicator_of_mem (mem_compl ht), Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact Real.rpow_le_one_of_one_le_of_nonpos hlarge (neg_nonpos.mpr ha)
  filter_upwards [hnear] with x hx
  have h₁ : Integrable (fun t : ℝ ↦ f (x - t) * (unitBox).indicator (K a) t) := hx.integrable_swap
  have h₂ := (hf.comp_sub_left x).mul_bdd
    (hm.indicator measurableSet_Icc.compl).aestronglyMeasurable (Eventually.of_forall hbound)
  apply (h₁.add h₂).congr
  apply Eventually.of_forall
  intro t
  by_cases ht : t ∈ unitBox <;> simp [ht]

/-- **The convolution of a nonnegative integrable input with an inverse power is finite a.e.**
If $0<a<1$ and $f:\mathbb R\to[0,\infty)$ is Lebesgue integrable, then
$\int_{\mathbb R} f(x-t)|t|^{-a}\,dt$ is finite for almost every $x$. The value of the kernel
at $t=0$ is immaterial.

Source: posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*,
version 5.0, §15.5, Exercise 15.20, p. 158, https://bass.math.uconn.edu/. The hint on p. 444
separates a locally integrable singularity from a bounded tail. -/
theorem ae_lintegral_inverse_power_convolution_lt_top {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    {f : ℝ → ℝ} (hf : Integrable f) (hn : ∀ y, 0 ≤ f y) :
    ∀ᵐ x : ℝ, (∫⁻ t : ℝ, ENNReal.ofReal (f (x - t) * |t| ^ (-a))) < ∞ := by
  filter_upwards [ae_integrable_inverse_power_convolution ha.le ha' hf] with x hx
  have hp := Eventually.of_forall (f := ae volume) fun t : ℝ ↦
    mul_nonneg (hn (x - t)) (Real.rpow_nonneg (abs_nonneg t) (-a))
  rw [← ofReal_integral_eq_lintegral_ofReal hx hp]
  exact ENNReal.ofReal_lt_top

/-- **An inverse-power convolution can diverge at the origin.**
For each $a>0$, some nonnegative integrable real function $f$ satisfies
$\int f(-t)|t|^{-a}\,dt=+\infty$. Thus, even for $0<a<1$, the exceptional null set in the
almost-everywhere finiteness result cannot in general be removed.

Source: derived here. The almost-everywhere finiteness statement, not this exceptional-point
example, is posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*,
version 5.0, §15.5, Exercise 15.20, p. 158, https://bass.math.uconn.edu/. -/
theorem exists_infinite_inverse_power_convolution_at_zero {a : ℝ} (ha : 0 < a) :
    ∃ f : ℝ → ℝ, (∀ y, 0 ≤ f y) ∧ Integrable f ∧
      (∫⁻ t : ℝ, ENNReal.ofReal (f (-t) * |t| ^ (-a))) = ∞ := by
  let f := (unitBox).indicator (K (1 - a))
  have hn (y : ℝ) : 0 ≤ f y := indicator_nonneg (fun t _ ↦ Real.rpow_nonneg (abs_nonneg t) _) y
  have hi : Integrable f := integrable_truncated_kernel (by linarith)
  refine ⟨f, hn, hi, ?_⟩
  have hm : Measurable f := (by fun_prop : Measurable (K (1 - a))).indicator measurableSet_Icc
  by_contra hfin
  have hm' : Measurable (fun t : ℝ ↦ f (-t) * |t| ^ (-a)) :=
    (hm.comp measurable_neg).mul (by fun_prop : Measurable (K a))
  have hp' := Eventually.of_forall (f := ae volume) fun t : ℝ ↦
    mul_nonneg (hn (-t)) (Real.rpow_nonneg (abs_nonneg t) (-a))
  have hi' : Integrable (fun t : ℝ ↦ f (-t) * |t| ^ (-a)) :=
    (lintegral_ofReal_ne_top_iff_integrable hm'.aestronglyMeasurable hp').mp hfin
  have hp : IntegrableOn (fun t : ℝ ↦ t ^ (-1 : ℝ)) (Ioo 0 1) := by
    apply hi'.integrableOn.congr_fun _ measurableSet_Ioo
    intro t ht
    have ht' : -t ∈ unitBox := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    change f (-t) * |t| ^ (-a) = t ^ (-1 : ℝ)
    rw [show f (-t) = |(-t)| ^ (-(1 - a)) from indicator_of_mem ht' _, abs_neg,
      abs_of_pos ht.1, ← Real.rpow_add ht.1]
    ring_nf
  exact (lt_irrefl (-1 : ℝ)) ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp hp)

end MeasureTheory
