/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Integrable sums of inverse-root peaks at dense centers

A translated peak has a prescribed mass but exceeds every finite level on a small interval
next to its center. A summable positive weighting preserves these local peaks without making
the total mass infinite.
-/

public section

open Set Filter MeasureTheory Real intervalIntegral
open scoped Topology ENNReal NNReal

namespace MeasureTheory

/-- **The unit cutoff inverse-square-root peak.**
On the real line this function is $|x|^{-1/2}$ for $0<|x|\le1$ and zero elsewhere, including
at the origin. The value chosen at the singular point does not affect its Lebesgue integral.

Source: the kernel's integral is posed as an exercise in Richard F. Bass, *Real Analysis for
Graduate Students*, version 5.0, §9.2, Exercise 9.3(1), p. 80, https://bass.math.uconn.edu/.
Here the value at the origin is fixed to zero. -/
@[expose] noncomputable def cutoffInverseRoot (x : ℝ) : ℝ :=
  (Iic (1 : ℝ)).indicator (fun t ↦ t ^ (-(1 / 2) : ℝ)) |x|

private lemma measurable_peak : Measurable cutoffInverseRoot :=
  ((measurable_id.pow_const (-(1 / 2) : ℝ)).indicator measurableSet_Iic).comp
    (continuous_abs.measurable)

private lemma peak_nonneg (x : ℝ) : 0 ≤ cutoffInverseRoot x :=
  indicator_apply_nonneg (fun _ ↦ rpow_nonneg (abs_nonneg x) _)

/-- **The truncated inverse-square-root peak has Lebesgue integral four.**
The unit cutoff inverse-square-root peak is integrable on the line. Its mass is four, with
two units contributed by each side of zero.

Source: the evaluation is posed as an exercise in Richard F. Bass, *Real Analysis for Graduate
Students*, version 5.0, §9.2, Exercise 9.3(1), p. 80, https://bass.math.uconn.edu/.
The numerical value is calculated here. -/
theorem integral_cutoffInverseRoot :
    Integrable cutoffInverseRoot ∧ (∫ x, cutoffInverseRoot x) = 4 := by
  have he : (∫ x, cutoffInverseRoot x) = 4 := by
    unfold cutoffInverseRoot
    rw [integral_comp_abs, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic,
      ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by norm_num))]
    norm_num [zero_rpow]
  refine ⟨?_, he⟩
  by_contra hn
  rw [MeasureTheory.integral_undef hn] at he
  norm_num at he

private lemma peak_near_zero (T : ℝ) : ∃ δ > 0, ∀ x ∈ Ioo (0 : ℝ) δ, T < cutoffInverseRoot x := by
  have hh := (tendsto_rpow_neg_nhdsGT_zero (show (-(1 / 2) : ℝ) < 0 by norm_num))
    |>.eventually_gt_atTop T
  have he : ∀ᶠ x in 𝓝[>] (0 : ℝ), T < cutoffInverseRoot x := by
    filter_upwards [hh, Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with x hx hs
    simpa only [cutoffInverseRoot, abs_of_pos hs.1, indicator_of_mem (s := Iic 1) hs.2] using hx
  obtain ⟨δ, hδ, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  exact ⟨δ, hδ, fun _ hx ↦ h hx⟩

/-- **Positive mixtures of inverse-root peaks at dense centers are essentially unbounded locally.**
Let $(d_n)$ be dense in $\mathbb R$ and let $w_n>0$ sum to one. The sum of the translates
$w_n g(x-d_n)$ of the unit cutoff inverse-square-root peak $g$ is integrable and has mass
four. Inside each nonempty bounded open interval, every finite level is exceeded on a set of
positive Lebesgue measure. The nonnegative series is understood almost everywhere.

Source: derived here. The evaluation with dyadic weights and rational centers is posed as an
exercise in Richard F. Bass, *Real Analysis for Graduate Students*, version 5.0, §9.2,
Exercise 9.3(2), p. 80, https://bass.math.uconn.edu/. The book notes unboundedness on each
open interval. Positive-measure superlevel sets and arbitrary dense centers are proved here. -/
theorem dense_inverseRoot_mixture {d : ℕ → ℝ} (hd : DenseRange d) {w : ℕ → ℝ≥0}
    (hw : ∀ n, 0 < w n) (hs : (∑' n, (w n : ℝ≥0∞)) = 1) :
    let f := fun x : ℝ ↦ ∑' n, (w n : ℝ) * cutoffInverseRoot (x - d n)
    Integrable f ∧ (∫ x, f x) = 4 ∧ ∀ a b : ℝ, a < b → ∀ T : ℝ,
      0 < volume (Ioo a b ∩ {x | T < f x}) := by
  let U (n : ℕ) (x : ℝ) := (w n : ℝ≥0∞) * ENNReal.ofReal (cutoffInverseRoot (x - d n))
  let S (x : ℝ) := ∑' n, U n x
  have hm (n : ℕ) : Measurable (U n) := (measurable_peak.comp (measurable_id.sub_const _)
    |>.ennreal_ofReal).const_mul _
  have hpeak : (∫⁻ x, ENNReal.ofReal (cutoffInverseRoot x)) = 4 := by
    rw [← ofReal_integral_eq_lintegral_ofReal integral_cutoffInverseRoot.1
      (Eventually.of_forall peak_nonneg), integral_cutoffInverseRoot.2]; norm_num
  have hmass : (∫⁻ x, S x) = 4 := by
    rw [show (∫⁻ x, S x) = _ from lintegral_tsum (fun n ↦ (hm n).aemeasurable)]
    have hu (n : ℕ) : (∫⁻ x, U n x) = (w n : ℝ≥0∞) * 4 := by
      rw [show (∫⁻ x, U n x) = _ from lintegral_const_mul _
        ((measurable_peak.comp (measurable_id.sub_const _)).ennreal_ofReal)]
      simp only [lintegral_sub_right_eq_self (fun y ↦ ENNReal.ofReal (cutoffInverseRoot y)), hpeak]
    simp only [hu, ENNReal.tsum_mul_right, hs, one_mul]
  have hS : AEMeasurable S volume := AEMeasurable.tsum fun n ↦ (hm n).aemeasurable
  have hfin := ae_lt_top' hS (hmass.trans_ne (by norm_num))
  have he (x : ℝ) : (S x).toReal = ∑' n, (w n : ℝ) * cutoffInverseRoot (x - d n) := by
    rw [show (S x).toReal = _ from ENNReal.tsum_toReal_eq (f := fun n ↦ U n x)
      (fun n ↦ ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)]
    simp only [U, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal (peak_nonneg _)]
  dsimp only
  simp_rw [← he]
  refine ⟨integrable_toReal_of_lintegral_ne_top hS (hmass.trans_ne (by norm_num)), ?_, ?_⟩
  · rw [integral_toReal hS hfin, hmass]; norm_num
  · intro a b hab T
    obtain ⟨n, hn⟩ := hd.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hab)
    have hpos : 0 < (w n : ℝ) := (w n).coe_pos.mpr (hw n)
    obtain ⟨δ, hδ, hlarge⟩ := peak_near_zero (T / (w n : ℝ))
    let c := min b (d n + δ)
    have hc : d n < c := lt_min hn.2 (lt_add_of_pos_right _ hδ)
    refine (show 0 < volume (Ioo (d n) c) by simp [volume_Ioo, hc]).trans_le (measure_mono_ae ?_)
    filter_upwards [hfin] with x hx hxc
    have hxd : x - d n ∈ Ioo (0 : ℝ) δ :=
      ⟨sub_pos.mpr hxc.1, sub_lt_iff_lt_add.mpr (by
        linarith [hxc.2.trans_le (min_le_right b (d n + δ))])⟩
    refine ⟨⟨hn.1.trans hxc.1, hxc.2.trans_le (min_le_left _ _)⟩, ?_⟩
    have hl := ENNReal.toReal_mono hx.ne (le_tsum (fun i ↦ U i x) n)
    have hlt := (div_lt_iff₀ hpos).mp (hlarge _ hxd)
    rw [mul_comm] at hlt
    exact hlt.trans_le (by simpa [U, peak_nonneg] using hl)

/-- **Dyadic peaks at the rationals have integral four but no local upper bound.**
Enumerate the rationals by $q_0,q_1,\ldots$ and sum $2^{-n-1}g(x-q_n)$ over $n\ge0$, where
$g$ is the unit cutoff inverse-square-root peak. The resulting function is integrable with
integral four and takes arbitrarily large values in every nonempty open interval.

Source: the evaluation is posed as an exercise in Richard F. Bass, *Real Analysis for Graduate
Students*, version 5.0, §9.2, Exercise 9.3(2), p. 80, https://bass.math.uconn.edu/.
The exercise notes the local unboundedness; the integral is evaluated here. The zero-based
index uses weights $2^{-n-1}$ to retain the normalization of the exercise. -/
theorem rational_dyadic_inverseRoot_integral (q : ℕ ≃ ℚ) :
    let f := fun x : ℝ ↦ ∑' n : ℕ, ((2 : ℝ)⁻¹) ^ (n + 1) * cutoffInverseRoot (x - q n)
    Integrable f ∧ (∫ x, f x) = 4 ∧ ∀ a b : ℝ, a < b → ∀ T : ℝ, ∃ x ∈ Ioo a b, T < f x := by
  let d (n : ℕ) := (q n : ℝ)
  have hd : DenseRange d := by
    change Dense (range (((↑) : ℚ → ℝ) ∘ q))
    rw [range_comp, q.surjective.range_eq, image_univ]
    exact Rat.denseRange_cast
  let w (n : ℕ) := ((2 : ℝ≥0)⁻¹) ^ (n + 1)
  have hs : (∑' n, (w n : ℝ≥0∞)) = 1 := by
    simp only [w, ENNReal.coe_pow, ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0),
      ENNReal.coe_ofNat, ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.inv_mul_cancel (by norm_num) (by finiteness)
  have H := dense_inverseRoot_mixture hd (w := w) (fun n ↦ by dsimp [w]; positivity) hs
  dsimp only
  simp only [w, NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_ofNat, d] at H
  refine ⟨H.1, H.2.1, fun a b hab T ↦ ?_⟩
  obtain ⟨x, hx, hT⟩ := nonempty_of_measure_ne_zero (H.2.2 a b hab T).ne'
  exact ⟨x, hx, hT⟩

end MeasureTheory
