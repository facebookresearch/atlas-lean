/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.Poisson
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Concentration of the disk Poisson kernel away from its distinguished boundary point -/

public section

namespace Circle

open MeasureTheory Filter Set Complex
open scoped Topology

/-- **A radial tail bound for the disk Poisson kernel.** Let $0\le r<1$, $\delta>0$ and
$1-r\le\delta/2$. For any $z$ on the complex unit circle with $|z-1|\ge\delta$, the kernel
$P_r(z)=(1-r^2)/|z-r|^2$ satisfies $|P_r(z)|\le(1-r^2)/(\delta/2)^2$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §11A, proof of
result 11.16(c), p. 346, https://measure.axler.net/. The explicit non-strict bound is derived
here from the denominator estimate. On the unit circle $|z-r|=|1-rz|$ for real $r$. -/
theorem norm_poissonKernel_radial_le {δ r : ℝ} (hδ : 0 < δ) (hr : 0 ≤ r) (hr' : r < 1)
    (hclose : 1 - r ≤ δ / 2) (z : Circle) (hz : δ ≤ ‖(z : ℂ) - 1‖) :
    ‖poissonKernel 0 (r : ℂ) z‖ ≤ (1 - r ^ 2) / (δ / 2) ^ 2 := by
  have htri := dist_triangle (z : ℂ) (r : ℂ) 1
  simp only [dist_eq_norm] at htri
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr hr'.le)] at htri
  norm_cast at htri
  have hden : δ / 2 ≤ ‖(z : ℂ) - r‖ := by linarith
  have hnum : 0 ≤ 1 - r ^ 2 := by nlinarith [mul_nonneg hr (sub_nonneg.mpr hr'.le)]
  simp only [poissonKernel_def, sub_zero, Circle.norm_coe, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hr, one_pow, abs_of_nonneg (div_nonneg hnum (sq_nonneg _))]
  exact div_le_div_of_nonneg_left hnum (by positivity) (pow_le_pow_left₀ (by positivity) hden 2)

private theorem eventually_radial_window {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ r in 𝓝[<] (1 : ℝ), 0 ≤ r ∧ r < 1 ∧ 1 - r ≤ δ / 2 := by
  have h : max 0 (1 - δ / 2) < (1 : ℝ) := max_lt_iff.mpr ⟨zero_lt_one, by linarith⟩
  filter_upwards [Ioo_mem_nhdsLT h] with r hr
  exact ⟨(le_max_left _ _).trans hr.1.le, hr.2, by linarith [(le_max_right _ _).trans hr.1.le]⟩

private theorem tendsto_tail_bound (δ : ℝ) :
    Tendsto (fun r : ℝ ↦ (1 - r ^ 2) / (δ / 2) ^ 2) (𝓝[<] 1) (𝓝 0) := by
  have hc : Continuous (fun r : ℝ ↦ (1 - r ^ 2) / (δ / 2) ^ 2) := by fun_prop
  simpa using (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))

/-- **Uniform decay away from the peak.** Fix $\delta>0$. As $r$ tends to one from below,
$P_r(z)=(1-r^2)/|z-r|^2$ converges to zero uniformly on the part of the complex unit circle
where $|z-1|\ge\delta$. The set of such points may be empty.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §11A, proof of
result 11.16(c), p. 346, https://measure.axler.net/. Uniform decay of the kernel itself is
derived here from the estimate used there to prove vanishing of the integrated tail. -/
theorem tendstoUniformlyOn_poissonKernel_radial_off_one {δ : ℝ} (hδ : 0 < δ) :
    TendstoUniformlyOn (fun (r : ℝ) (z : Circle) ↦ poissonKernel 0 (r : ℂ) z)
      (fun _ ↦ 0) (𝓝[<] 1) {z : Circle | δ ≤ ‖(z : ℂ) - 1‖} := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [eventually_radial_window hδ, (tendsto_tail_bound δ).eventually_lt_const hε]
    with r hr hbound
  intro z hz
  rw [dist_zero_left]
  exact (norm_poissonKernel_radial_le hδ hr.1 hr.2.1 hr.2.2 z hz).trans_lt hbound

/-- **Vanishing Poisson mass outside a fixed boundary neighborhood.** For $T\in\mathbb R$, let
$m$ be a finite positive Borel measure on $\mathbb R/T\mathbb Z$ and $z$ its canonical map to the
unit circle: $z(t)=\exp(2\pi i t/T)$ if $T\ne0$, and $z(t)=1$ if $T=0$. Given $\delta>0$,
the integral of $P_r(z(t))=(1-r^2)/|z(t)-r|^2$ over $|z(t)-1|\ge\delta$ tends to zero as
$r\uparrow1$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §11A, result
11.16(c), p. 346, https://measure.axler.net/. Positive period and normalized angular measure
recover Axler's setting; the form for arbitrary $T$ and finite Borel measure is derived here. -/
theorem tendsto_setIntegral_poissonKernel_radial_off_one {T : ℝ}
    (m : Measure (AddCircle T)) [IsFiniteMeasure m] {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun r : ℝ ↦ ∫ t in {t : AddCircle T | δ ≤ ‖(AddCircle.toCircle t : ℂ) - 1‖},
      poissonKernel 0 (r : ℂ) (AddCircle.toCircle t) ∂m) (𝓝[<] 1) (𝓝 0) := by
  let s := {t : AddCircle T | δ ≤ ‖(AddCircle.toCircle t : ℂ) - 1‖}
  have hs : MeasurableSet s := measurableSet_le measurable_const <|
    ((continuous_subtype_val.comp AddCircle.continuous_toCircle).sub
      continuous_const).norm.measurable
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) _
    (by simpa only [zero_mul] using (tendsto_tail_bound δ).mul_const ((m.restrict s).real univ))
  filter_upwards [eventually_radial_window hδ] with r hr
  apply norm_integral_le_of_norm_le_const
  filter_upwards [ae_restrict_mem hs] with t ht
  exact norm_poissonKernel_radial_le hδ hr.1 hr.2.1 hr.2.2 (AddCircle.toCircle t) ht

end Circle
