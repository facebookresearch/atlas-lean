/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Differentiation of Lebesgue integrals on the real line

This module treats centered interval averages and an indefinite integral with lower endpoint at
negative infinity.

Source: proved here. See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, https://measure.axler.net/.
-/

public section

open MeasureTheory Set Filter Metric
open scoped Topology

namespace Real

variable {f : ℝ → ℝ}

private lemma average_closedBall_eq_interval {x t : ℝ} (ht : 0 < t) (g : ℝ → ℝ) :
    (⨍ y in closedBall x t, g y) = (2 * t)⁻¹ * ∫ y in x - t..x + t, g y := by
  rw [setAverage_eq, Real.volume_real_closedBall ht.le, smul_eq_mul, Real.closedBall_eq_Icc,
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by linarith)]

/-- **Vanishing mean oscillation on centered intervals.** For a Lebesgue integrable real function
$f$ on $\mathbb R$, at almost every $x$ the integral of $|f(y)-f(x)|$ from $x-t$ to $x+t$,
 divided by $2t$, tends to zero as $t$ tends to zero through positive values.

Source: proved here. See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, https://measure.axler.net/. -/
theorem ae_tendsto_interval_mean_abs_sub (hf : Integrable f) :
    ∀ᵐ x, Tendsto (fun t : ℝ ↦ (2 * t)⁻¹ * ∫ y in x - t..x + t, |f y - f x|) (𝓝[>] 0) (𝓝 0) := by
  have h := IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume hf.locallyIntegrable 1
  filter_upwards [h] with x hx
  have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), x ∈ closedBall x (1 * t) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa using mem_closedBall_self (x := x) (le_of_lt ht)
  refine (hx (fun _ : ℝ ↦ x) id tendsto_id hmem).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simpa only [id_eq, Real.norm_eq_abs] using average_closedBall_eq_interval ht (fun y ↦ |f y - f x|)

/-- **Centered averages recover an integrable function.** If $f:\mathbb R\to\mathbb R$ is
Lebesgue integrable, then at almost every $x$ the integral of $f$ from $x-t$ to $x+t$, divided
by $2t$, tends to $f(x)$ as $t$ decreases to zero.

Source: proved here. See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, https://measure.axler.net/. -/
theorem ae_tendsto_interval_mean (hf : Integrable f) :
    ∀ᵐ x, Tendsto (fun t : ℝ ↦ (2 * t)⁻¹ * ∫ y in x - t..x + t, f y) (𝓝[>] 0) (𝓝 (f x)) := by
  have h := IsUnifLocDoublingMeasure.ae_tendsto_average volume hf.locallyIntegrable 1
  filter_upwards [h] with x hx
  have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), x ∈ closedBall x (1 * t) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa using mem_closedBall_self (x := x) (le_of_lt ht)
  refine (hx (fun _ : ℝ ↦ x) id tendsto_id hmem).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact average_closedBall_eq_interval ht f

private lemma hasDerivAt_integral_Iic_of_interval {x : ℝ} (hf : Integrable f)
    (h : HasDerivAt (fun b ↦ ∫ y in 0..b, f y) (f x) x) :
    HasDerivAt (fun b ↦ ∫ y in Iic b, f y) (f x) x := by
  refine (h.add_const (∫ y in Iic 0, f y)).congr_of_eventuallyEq (Eventually.of_forall fun b ↦ ?_)
  exact sub_eq_iff_eq_add.mp (intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn)

/-- **Differentiating an indefinite integral at a point of continuity.** If
$f:\mathbb R\to\mathbb R$ is Lebesgue integrable and continuous at $x$, then
$b\mapsto\int_{-\infty}^b f$ has derivative $f(x)$ at $x$.

Source: proved here. See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, https://measure.axler.net/. -/
theorem hasDerivAt_integral_Iic_of_continuousAt {x : ℝ} (hf : Integrable f)
    (hx : ContinuousAt f x) : HasDerivAt (fun b ↦ ∫ y in Iic b, f y) (f x) x :=
  hasDerivAt_integral_Iic_of_interval hf (intervalIntegral.integral_hasDerivAt_right
    hf.intervalIntegrable hf.aestronglyMeasurable.stronglyMeasurableAtFilter hx)

/-- **Almost-everywhere differentiation of an indefinite integral.** For any Lebesgue integrable
$f:\mathbb R\to\mathbb R$, the function $b\mapsto\int_{-\infty}^b f$ has derivative $f(x)$
at almost every $x$.

Source: proved here. See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, https://measure.axler.net/. -/
theorem ae_hasDerivAt_integral_Iic (hf : Integrable f) :
    ∀ᵐ x, HasDerivAt (fun b ↦ ∫ y in Iic b, f y) (f x) x :=
  (_root_.LocallyIntegrable.ae_hasDerivAt_integral hf.locallyIntegrable).mono
    fun _ h ↦ hasDerivAt_integral_Iic_of_interval hf (h 0)

/-- **A measurable subset cannot halve every initial interval.** There is no Lebesgue measurable
subset $E$ of $[0,1]$ for which $E\cap[0,b]$ has Lebesgue measure $b/2$ for every
$b\in[0,1]$.

Source: proved here. See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, https://measure.axler.net/. -/
theorem not_exists_measure_inter_Icc_eq_half :
    ¬ ∃ E : Set ℝ, E ⊆ Icc 0 1 ∧ NullMeasurableSet E volume ∧
      ∀ b ∈ Icc 0 1, volume.real (E ∩ Icc 0 b) = b / 2 := by
  rintro ⟨E, hE, hm, hhalf⟩
  let f := E.indicator (fun _ ↦ (1 : ℝ))
  have hf : Integrable f := (integrable_indicator_iff₀ hm).2 <|
    integrableOn_const ((measure_mono hE).trans_lt measure_Icc_lt_top).ne
  have hF : EqOn (fun b ↦ ∫ y in Iic b, f y) (fun b ↦ b / 2) (Icc 0 1) := by
    intro b hb
    have hset : E ∩ Iic b = E ∩ Icc 0 b := by
      ext y
      exact ⟨fun h ↦ ⟨h.1, (hE h.1).1, h.2⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩
    change (∫ y in Iic b, f y) = b / 2
    rw [show (∫ y in Iic b, f y) = volume.real (E ∩ Iic b) by
      simp only [f, integral_indicator₀ (hm.mono Measure.restrict_le_self),
        Measure.restrict_restrict₀ (hm.mono Measure.restrict_le_self), setIntegral_const,
        smul_eq_mul, mul_one], hset, hhalf b hb]
  obtain ⟨x, hx, hd⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (show volume (Ioo (0 : ℝ) 1) ≠ 0 by simp) (ae_restrict_of_ae (ae_hasDerivAt_integral_Iic hf))
  have hdx := (hF.eventuallyEq_of_mem (Icc_mem_nhds hx.1 hx.2)).hasDerivAt_iff.mp hd
  have hdf : f x = 1 / 2 := hdx.unique (by simpa using (hasDerivAt_id x).div_const 2)
  by_cases h : x ∈ E <;> norm_num [f, h] at hdf

end Real
