/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Indefinite integrals from the left end of the line

Absolute continuity of the integral controls increments independently of the endpoints.
For differentiation, only the mass to the left of each finite endpoint matters; integrability
on the entire line is not necessary.
-/

public section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace Real

private lemma integral_Iio_increment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b : ℝ} (ha : IntegrableOn f (Iio a)) (hb : IntegrableOn f (Iio b)) :
    (∫ t in Iio b, f t) - (∫ t in Iio a, f t) = ∫ t in a..b, f t := by
  rw [← integral_Iic_eq_integral_Iio, ← integral_Iic_eq_integral_Iio (x := a)]
  exact intervalIntegral.integral_Iic_sub_Iic ((integrableOn_congr_set_ae Iio_ae_eq_Iic).mp ha)
    ((integrableOn_congr_set_ae Iio_ae_eq_Iic).mp hb)

/-- **Uniform continuity of the integral over a left half-line.**
For a real-valued Borel measurable function $f$ on $\mathbb R$ with
$\int_{\mathbb R}|f|\,d\lambda<\infty$, the function $x\mapsto\int_{(-\infty,x)}f\,d\lambda$
is uniformly continuous on $\mathbb R$. Here $\lambda$ denotes Lebesgue measure.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §3B, Exercise 3,
p. 99, https://measure.axler.net/. -/
theorem uniformContinuous_integral_Iio_of_finite_lintegral {f : ℝ → ℝ} (hm : Measurable f)
    (hfin : (∫⁻ x, ‖f x‖ₑ) ≠ ∞) : UniformContinuous (fun x ↦ ∫ t in Iio x, f t) := by
  have hf : Integrable f := ⟨hm.aestronglyMeasurable, hfin.lt_top⟩
  rw [EMetric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := exists_pos_setLIntegral_lt_of_measure_lt hfin hε.ne'
  refine ⟨δ, hδ, fun {a b} hab ↦ ?_⟩
  have ht : volume (uIoc b a) < δ := by
    simpa only [Real.volume_uIoc, edist_dist, Real.dist_eq] using hab
  rw [edist_dist, dist_eq_norm, integral_Iio_increment hf.integrableOn hf.integrableOn,
    intervalIntegral.norm_intervalIntegral_eq, ofReal_norm]
  exact (eNorm_integral_le_lintegral_eNorm _).trans_lt (h _ ht)

private theorem ae_hasDerivAt_integral_Iio_of_integrableOn {f : ℝ → ℝ}
    (hf : ∀ b : ℝ, IntegrableOn f (Iio b)) :
    ∀ᵐ x, HasDerivAt (fun b ↦ ∫ t in Iio b, f t) (f x) x := by
  have hloc : LocallyIntegrable f volume := fun x ↦
    ⟨Iio (x + 1), Iio_mem_nhds (by linarith), hf _⟩
  filter_upwards [_root_.LocallyIntegrable.ae_hasDerivAt_integral hloc] with x hx
  apply ((hx 0).add_const (∫ t in Iio 0, f t)).congr_of_eventuallyEq
  exact Eventually.of_forall fun b ↦ sub_eq_iff_eq_add.mp (integral_Iio_increment (hf 0) (hf b))

/-- **Differentiation with finite absolute integral on each left half-line.**
Let $f:\mathbb R\to\mathbb R$ be Lebesgue measurable and write $\lambda$ for Lebesgue measure.
Suppose $\int_{(-\infty,b)}|f|\,d\lambda<\infty$ for every real $b$. Then the function
$b\mapsto\int_{(-\infty,b)}f\,d\lambda$ has derivative $f(x)$ at $\lambda$-almost every $x$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §4B, Exercise 4,
p. 115, referring to 4.19, p. 111, https://measure.axler.net/. -/
theorem ae_hasDerivAt_integral_Iio_of_left_finite {f : ℝ → ℝ} (hm : NullMeasurable f volume)
    (hf : ∀ b : ℝ, (∫⁻ t in Iio b, ‖f t‖ₑ) ≠ ∞) :
    ∀ᵐ x, HasDerivAt (fun b ↦ ∫ t in Iio b, f t) (f x) x :=
  ae_hasDerivAt_integral_Iio_of_integrableOn fun b ↦
    ⟨hm.aemeasurable.aestronglyMeasurable.restrict, (hf b).lt_top⟩

/-- **A vanishing left primitive forces an integrable function to vanish almost everywhere.**
Let $h:\mathbb R\to\mathbb R$ be Lebesgue integrable. If $\int_{(-\infty,s)}h\,d\lambda=0$
for every real $s$, then $h=0$ Lebesgue-almost everywhere, with $\lambda$ Lebesgue measure.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §4B, Exercise 6,
p. 115, https://measure.axler.net/; Definition 3.40, p. 95, uses measurable real functions.
The formulation for a function integrable up to an almost-everywhere representative is derived
here; a change on a null set preserves every left integral and the conclusion. -/
theorem ae_eq_zero_of_integral_Iio_eq_zero {h : ℝ → ℝ} (hh : Integrable h)
    (hzero : ∀ s : ℝ, (∫ t in Iio s, h t) = 0) : h =ᵐ[volume] 0 := by
  filter_upwards [ae_hasDerivAt_integral_Iio_of_integrableOn (fun _ ↦ hh.integrableOn)] with x hx
  rw [show (fun b ↦ ∫ t in Iio b, h t) = fun _ ↦ 0 from funext hzero] at hx
  exact hx.unique (hasDerivAt_const x 0)

end Real
