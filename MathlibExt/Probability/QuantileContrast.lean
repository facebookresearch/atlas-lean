/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Quantile
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Paired quantile integrals

The contrast pairs the levels `t` and `1 - t` of a real profile. For integrable profiles
it is also the integral with weight `-1` below the median and `1` above it. A separate
change-of-variables lemma gives the quantiles of a positively rescaled, translated law.
-/

@[expose] public section

open MeasureTheory Set

namespace ProbabilityTheory

/-- At every level `0 < t < 1`, the quantile of the image of a real probability law `ν`
under `x ↦ a + b * x`, with `b > 0`, is `a + b * cdfQuantile ν t`.

Sources: derived here from the generalized-inverse characterization `cdfQuantile_le_iff`. -/
theorem cdfQuantile_map_posAffine (ν : ProbabilityMeasure ℝ) (a : ℝ) {b t : ℝ}
    (hb : 0 < b) (ht : t ∈ Ioo 0 1) :
    cdfQuantile (ν.map (fun x ↦ a + b * x)) t = a + b * cdfQuantile ν t := by
  have hm : Measurable (fun x : ℝ ↦ a + b * x) :=
    measurable_const.add (measurable_const.mul measurable_id)
  have hc (y : ℝ) : cdf (ν.map (fun x ↦ a + b * x)) y = cdf ν ((y - a) / b) := by
    rw [cdf_eq_real, cdf_eq_real, ProbabilityMeasure.toMeasure_map,
      map_measureReal_apply hm measurableSet_Iic]
    congr 1
    ext x
    change a + b * x ≤ y ↔ x ≤ (y - a) / b
    rw [le_div_iff₀ hb, mul_comm x b]
    constructor <;> intro h <;> linarith
  have hle (y : ℝ) : cdfQuantile (ν.map (fun x ↦ a + b * x)) t ≤ y ↔
      a + b * cdfQuantile ν t ≤ y := by
    rw [cdfQuantile_le_iff _ ht, hc, ← cdfQuantile_le_iff _ ht, le_div_iff₀ hb,
      mul_comm (cdfQuantile ν t) b]
    constructor <;> intro h <;> linarith
  exact le_antisymm ((hle _).2 le_rfl) ((hle _).1 le_rfl)

/-- For any real profile `f`, its paired quantile integral is the Lebesgue integral of
`f (1 - t) - f t` from zero to one half. Its real value is zero for a nonintegrable gap,
following the interval-integral convention; the endpoint values of `f` do not matter.

Sources: J. Miao et al., PNAS (2022), Methods, doi:10.1073/pnas.2212959119. -/
noncomputable def pairedQuantileIntegral (f : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..(1 / 2), f (1 - t) - f t

/-- Profiles agreeing on `(0,1)` have the same paired quantile integral, regardless of
values at either endpoint.

Sources: derived here from the paired integral in Miao et al., doi:10.1073/pnas.2212959119. -/
theorem pairedQuantileIntegral_congr {f g : ℝ → ℝ} (h : EqOn f g (Ioo 0 1)) :
    pairedQuantileIntegral f = pairedQuantileIntegral g := by
  apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
  intro t ht
  obtain ⟨ht₀, ht₁⟩ := ht
  exact congrArg₂ (· - ·) (h ⟨by linarith, by linarith⟩) (h ⟨ht₀, by linarith⟩)

/-- Adding a constant `a` to a profile `b * f` cancels from every paired difference;
the resulting integral is `b` times the original one, for all real `a,b` and profiles `f`.

Sources: derived here from the paired integral in Miao et al., doi:10.1073/pnas.2212959119. -/
theorem pairedQuantileIntegral_affine (a b : ℝ) (f : ℝ → ℝ) :
    pairedQuantileIntegral (fun t ↦ a + b * f t) = b * pairedQuantileIntegral f := by
  unfold pairedQuantileIntegral
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  ring

/-- The paired quantile integral is nonnegative for a profile nondecreasing on `(0,1)`.

Sources: derived here from the upper-minus-lower contrast in Miao et al.,
doi:10.1073/pnas.2212959119. -/
theorem pairedQuantileIntegral_nonneg {f : ℝ → ℝ} (h : MonotoneOn f (Ioo 0 1)) :
    0 ≤ pairedQuantileIntegral f := by
  rw [pairedQuantileIntegral, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
    integral_Ioc_eq_integral_Ioo]
  apply setIntegral_nonneg measurableSet_Ioo
  intro t ht
  obtain ⟨ht₀, ht₁⟩ := ht
  exact sub_nonneg.mpr (h ⟨ht₀, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith))

/-- If the real probability law `ν` has finite first absolute moment, the gap between its
quantiles at `1 - t` and `t` is Lebesgue integrable from zero to one half. No continuity
or strict monotonicity of the quantile is required.

Sources: derived here from the inverse-transform identity `map_cdfQuantile_restrict_Icc`. -/
theorem intervalIntegrable_cdfQuantile_gap_of_integrable (ν : ProbabilityMeasure ℝ)
    (hν : Integrable id (ν : Measure ℝ)) :
    IntervalIntegrable (fun t ↦ cdfQuantile ν (1 - t) - cdfQuantile ν t) volume 0 (1 / 2) := by
  have hm : Integrable id ((volume.restrict (Icc (0 : ℝ) 1)).map (cdfQuantile ν)) := by
    rwa [map_cdfQuantile_restrict_Icc]
  have hq : IntervalIntegrable (cdfQuantile ν) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2
      (hm.comp_measurable (measurable_cdfQuantile ν))
  have hr : IntervalIntegrable (fun t ↦ cdfQuantile ν (1 - t)) volume 0 1 := by
    simpa only [sub_self, sub_zero] using hq.symm.comp_sub_left 1
  apply (hr.sub hq).mono_set
  rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), uIcc_of_le zero_le_one]
  exact Icc_subset_Icc le_rfl (by norm_num)

/-- For a profile strictly increasing on `(0,1)` whose reflected gap is integrable on
`(0,1/2)`, the paired quantile integral is strictly positive. The integrability assumption
ensures the spread is finite, even for profiles unbounded near zero or one.

Sources: derived here from the upper-minus-lower contrast in Miao et al.,
doi:10.1073/pnas.2212959119. -/
theorem pairedQuantileIntegral_pos {f : ℝ → ℝ} (h : StrictMonoOn f (Ioo 0 1))
    (hi : IntervalIntegrable (fun t ↦ f (1 - t) - f t) volume 0 (1 / 2)) :
    0 < pairedQuantileIntegral f := by
  apply intervalIntegral.intervalIntegral_pos_of_pos_on hi _ (by norm_num)
  intro t ht
  obtain ⟨ht₀, ht₁⟩ := ht
  exact sub_pos.mpr (h ⟨ht₀, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith))

/-- If `f` is Lebesgue integrable on the unit interval, its paired quantile integral is
its full integral with weight `-1` below one half and `1` at or above one half.

Sources: J. Miao et al., PNAS (2022), Methods, “Step 2: Estimate the quantile integral effect”,
doi:10.1073/pnas.2212959119; the change of variables is proved here. -/
theorem pairedQuantileIntegral_eq_signed {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) :
    pairedQuantileIntegral f = ∫ t in (0 : ℝ)..1, (if t < 1 / 2 then -1 else 1) * f t := by
  have h₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h₁ : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hl : IntervalIntegrable f volume 0 (1 / 2) := by
    apply hf.mono_set
    rw [uIcc_of_le h₀, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl h₁
  have hr : IntervalIntegrable f volume (1 / 2) 1 := by
    apply hf.mono_set
    rw [uIcc_of_le h₁, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc h₀ le_rfl
  have hrefl : IntervalIntegrable (fun t ↦ f (1 - t)) volume 0 (1 / 2) := by
    convert hr.symm.comp_sub_left 1 using 1 <;> norm_num
  let w := fun t : ℝ ↦ (if t < 1 / 2 then (-1 : ℝ) else 1) * f t
  have el : EqOn (fun t ↦ -f t) w (Ioo 0 (1 / 2)) := fun _ ht ↦ by
    simp only [w, ite_eq_left ht.2, neg_one_mul]
  have er : EqOn f w (Ioo (1 / 2) 1) := fun _ ht ↦ by
    simp only [w, ite_eq_right (not_lt.mpr ht.1.le), one_mul]
  have wl : IntervalIntegrable w volume 0 (1 / 2) := by
    apply hl.neg.congr_uIoo
    rwa [uIoo_of_le h₀]
  have wr : IntervalIntegrable w volume (1 / 2) 1 := by
    apply hr.congr_uIoo
    rwa [uIoo_of_le h₁]
  change pairedQuantileIntegral f = ∫ t in (0 : ℝ)..1, w t
  rw [← intervalIntegral.integral_add_adjacent_intervals wl wr,
    ← intervalIntegral.integral_congr_Ioo_of_le h₀ el,
    ← intervalIntegral.integral_congr_Ioo_of_le h₁ er, intervalIntegral.integral_neg,
    pairedQuantileIntegral, intervalIntegral.integral_sub hrefl hl,
    intervalIntegral.integral_comp_sub_left]
  norm_num
  ring

end ProbabilityTheory
