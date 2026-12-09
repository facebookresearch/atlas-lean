/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.PaymentCurve
public import MathlibExt.GameTheory.MechanismDesign.RegularHighPriceLimit

@[expose] public section

/-! # Raw regularity gives an extended regular law

The primitive of the right slope extends the raw curve from `(0,1)` to a continuous function
on `[0,1]`. Its uniform quantile realization has the original law because endpoints have zero
quantile mass. The realization theorem then identifies both endpoint revenues, including the
high-price limit, without assuming continuity at an endpoint or an attained monopoly price.
-/

open MeasureTheory Set Filter Topology
namespace MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing
open RevenueCurveLaw (rightSlope quantileLaw valueLaw)

private noncomputable def inside (z t : ℝ) : ℝ := (1 - t) * z + t / 2

private theorem inside_mem {z t : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    inside z t ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨hz0, hz1⟩ := hz
  obtain ⟨ht0, ht1⟩ := ht
  unfold inside
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr ht1.le) hz0,
    mul_nonneg (sub_nonneg.mpr ht1.le) (sub_nonneg.mpr hz1)]

private theorem inside_limit {f : ℝ → ℝ} (h : ContinuousOn f (Icc 0 1)) {z : ℝ}
    (hz : z ∈ Icc (0 : ℝ) 1) : Tendsto (fun t => f (inside z t)) (𝓝[>] 0) (𝓝 (f z)) := by
  have hc : Continuous (inside z) := by unfold inside; fun_prop
  have ht : Tendsto (inside z) (𝓝[>] 0) (𝓝 z) := by
    have hh : Tendsto (inside z) (𝓝[>] 0) (𝓝 (inside z 0)) :=
      hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [inside, sub_zero, one_mul, zero_div, add_zero] using hh
  exact (h z hz).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ht, by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht'
    exact Ioo_subset_Icc_self (inside_mem hz ht')⟩)

private theorem closed_concave {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 1))
    (hi : ConcaveOn ℝ (Ioo 0 1) f) : ConcaveOn ℝ (Icc 0 1) f := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul] at *
  have hz : a * x + b * y ∈ Icc (0 : ℝ) 1 :=
    (convex_Icc (0 : ℝ) 1) hx hy ha hb hab
  have he t : a * inside x t + b * inside y t = inside (a * x + b * y) t := by
    unfold inside
    linear_combination (t / 2) * hab
  apply le_of_tendsto_of_tendsto ((tendsto_const_nhds.mul (inside_limit hc hx)).add
    (tendsto_const_nhds.mul (inside_limit hc hy))) (inside_limit hc hz)
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
  simpa only [smul_eq_mul, he] using hi.2 (inside_mem hx ht) (inside_mem hy ht) ha hb hab

/-- A nonnegative probability law whose raw revenue curve is concave on positive quantiles
is regular in the extended-curve convention, including both endpoint conditions. -/
theorem extended_regular_of_raw {μ : Measure ℝ} [IsProbabilityMeasure μ] (h0 : μ (Iio 0) = 0)
    (hr : SingleItemPricing.IsRegular μ) : IsRegular μ := by
  let g := SingleItemPricing.revenueCurve μ
  have hn (q : ℝ) (hq : q ∈ Ioc (0 : ℝ) 1) : 0 ≤ g q :=
    mul_nonneg hq.1.le (SingleItemPricing.quantilePrice_nonneg h0 hq.1 hq.2)
  let f := fun s : ℝ => SingleItemPricing.limitAtZero g + ∫ q in (0 : ℝ)..s, rightSlope g q
  have hc : ContinuousOn f (Icc 0 1) := continuousOn_const.add
    (SingleItemPricing.continuousOn_primitive_rightSlope hr hn)
  have he : EqOn g f (Ioo (0 : ℝ) 1) := fun _ hq =>
    SingleItemPricing.eq_limitAtZero_add_integral hr hn hq.1 hq.2
  have hh : ConcaveOn ℝ (Icc 0 1) f := closed_concave hc
    ((hr.subset Ioo_subset_Ioc_self (convex_Ioo 0 1)).congr he)
  have hnonneg {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) : 0 ≤ f z := by
    apply ge_of_tendsto (inside_limit hc hz)
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    rw [← he (inside_mem hz ht)]
    exact hn _ (Ioo_subset_Ioc_self (inside_mem hz ht))
  have hmap : valueLaw f = μ := by
    unfold valueLaw quantileLaw
    rw [← SingleItemPricing.map_quantilePrice_restrict_Ioc h0]
    apply Measure.map_congr
    change ∀ᵐ q ∂volume.restrict (Ioc (0 : ℝ) 1), f q / q = SingleItemPricing.quantilePrice μ q
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := volume) (1 : ℝ))]
      with q hq hI
    rw [← he ⟨hI.1, lt_of_le_of_ne hI.2 hq⟩]
    change q * SingleItemPricing.quantilePrice μ q / q = _
    exact mul_div_cancel_left₀ _ hI.1.ne'
  exact hmap ▸ (isRegular_valueLaw hh hc (hnonneg ⟨le_rfl, zero_le_one⟩)
    (hnonneg ⟨zero_le_one, le_rfl⟩)).1

/-- **Compatibility with the public high-price limit.** For a regular law in the extended
convention, the private endpoint condition `p (1 - leftCDF μ p) → revenueCurve μ 0` is exactly the
public statement `p · μ [p, ∞) → limitAtZero (SingleItemPricing.revenueCurve μ)`. -/
theorem tendsto_extended_iff_public {μ : Measure ℝ} (h : IsRegular μ) :
    Tendsto (fun p => p * (1 - leftCDF μ p)) atTop (𝓝 (revenueCurve μ 0)) ↔
      Tendsto (fun p => p * μ.real (Ici p)) atTop
        (𝓝 (SingleItemPricing.limitAtZero (SingleItemPricing.revenueCurve μ))) := by
  let _ : IsProbabilityMeasure μ := h.1.1
  rw [raw_limit_eq_extended h]
  simp only [real_Ici_eq]

/-- The endpoint condition of `extended_regular_of_raw`, read through the public theorem. -/
theorem tendsto_extended_of_raw {μ : Measure ℝ} [IsProbabilityMeasure μ] (h0 : μ (Iio 0) = 0)
    (hr : SingleItemPricing.IsRegular μ) :
    Tendsto (fun p => p * (1 - leftCDF μ p)) atTop (𝓝 (revenueCurve μ 0)) :=
  (tendsto_extended_iff_public (extended_regular_of_raw h0 hr)).2
    (SingleItemPricing.tendsto_mul_real_Ici_limitAtZero h0 hr)

end MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing
