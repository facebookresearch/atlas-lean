/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap.Reduction

@[expose] public section

/-!
# Concrete regular laws

Laws of nonnegative values built as images of the uniform law on `(0, 1]`:

* `equalRevenueLaw`: the value `u⁻¹ - 1`, with `Pr[b ≥ p] = 1 / (1 + p)` for `p ≥ 0`. This is
  the limiting triangular law written `TRI(∞)` by Jin, Lu, Tang and Xiao, the limit of
  `TRI(N, 1/N)`; it is a genuine probability law with unbounded support, no value is infinite.
  Despite the name it is not the classical equal-revenue (Pareto) law on `[1, ∞)`: it earns
  `p / (1 + p) < 1` at every nonnegative price `p`.
* `cappedLaw c v`: the value `min v (c (u⁻¹ - 1))`, with `Pr[b ≥ p] = c / (c + p)` on `(0, v]`.
  For `0 < v`, `0 < q < 1` and `c = vq/(1-q)` it is the triangular law `TRI(v, q)` of Alaei
  et al. (2019); `triLaw v q` is this formula, totalized arbitrarily outside that range.
* `Measure.dirac 1`: the deterministic value `1`.

All three are regular in the sense of `IsRegularLaw`, and the refusal probabilities of
`cappedLaw` are exactly `triRefuse`.
-/

open MeasureTheory Set Filter

namespace MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap

/-- The uniform law on `(0, 1]`. -/
noncomputable def unitLaw : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)

instance : IsProbabilityMeasure unitLaw := by
  constructor
  simp [unitLaw, Real.volume_Ioc]

/-- The limiting triangular law `TRI(∞)`: value `u⁻¹ - 1` for `u` uniform on `(0, 1]`, with CDF
`x ↦ x / (x + 1)` on `[0, ∞)`. -/
noncomputable def equalRevenueLaw : Measure ℝ := unitLaw.map fun u => u⁻¹ - 1

/-- The capped law: value `min v (c (u⁻¹ - 1))` for `u` uniform on `(0, 1]`. -/
noncomputable def cappedLaw (c v : ℝ) : Measure ℝ := unitLaw.map fun u => min v (c * (u⁻¹ - 1))

/-- The law cappedLaw (vq/(1 − q)) v. For 0 < v and 0 < q < 1 it is the triangular law TRI(v, q)
of Alaei et al. (2019): Pr[b ≥ p] = vq/(vq + (1 − q)p) for 0 < p ≤ v and 0 for p > v. -/
noncomputable def triLaw (v q : ℝ) : Measure ℝ := cappedLaw (v * q / (1 - q)) v

lemma measurable_eqrev : Measurable fun u : ℝ => u⁻¹ - 1 := by fun_prop

lemma measurable_capped (c v : ℝ) : Measurable fun u : ℝ => min v (c * (u⁻¹ - 1)) := by
  fun_prop

instance : IsProbabilityMeasure equalRevenueLaw := by
  unfold equalRevenueLaw; infer_instance

instance (c v : ℝ) : IsProbabilityMeasure (cappedLaw c v) := by
  unfold cappedLaw; infer_instance

instance (v q : ℝ) : IsProbabilityMeasure (triLaw v q) := by
  unfold triLaw; infer_instance

lemma unitLaw_real (s : Set ℝ) : unitLaw.real s = volume.real (s ∩ Ioc 0 1) := by
  simp [unitLaw, measureReal_def, Measure.restrict_apply' measurableSet_Ioc]

lemma unitLaw_real_Ioc {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : unitLaw.real (Ioc 0 t) = t := by
  rw [unitLaw_real, Ioc_inter_Ioc, max_self, min_eq_left h1, Real.volume_real_Ioc_of_le h0,
    sub_zero]

lemma acceptProb_equalRevenueLaw {p : ℝ} (hp : 0 < p) :
    acceptProb equalRevenueLaw p = 1 / (1 + p) := by
  unfold acceptProb equalRevenueLaw
  rw [map_measureReal_apply measurable_eqrev measurableSet_Ici]
  have : (fun u : ℝ => u⁻¹ - 1) ⁻¹' Ici p ∩ Ioc 0 1 = Ioc 0 (1 / (1 + p)) ∩ Ioc 0 1 := by
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_Ici, mem_Ioc]
    constructor
    · rintro ⟨h, hu0, hu1⟩
      refine ⟨⟨hu0, ?_⟩, hu0, hu1⟩
      rw [le_div_iff₀ (by linarith)]
      have : p + 1 ≤ u⁻¹ := by linarith
      calc u * (1 + p) ≤ u * u⁻¹ := by nlinarith
        _ = 1 := mul_inv_cancel₀ hu0.ne'
    · rintro ⟨⟨hu0, hu⟩, -, hu1⟩
      refine ⟨?_, hu0, hu1⟩
      rw [le_div_iff₀ (by linarith)] at hu
      rw [le_sub_iff_add_le, le_inv_comm₀ (by linarith) hu0]
      rw [inv_eq_one_div, le_div_iff₀ (by linarith)]
      linarith
  rw [unitLaw_real, this, ← unitLaw_real, unitLaw_real_Ioc (by positivity)]
  · rw [div_le_one (by linarith)]; linarith

lemma acceptProb_equalRevenueLaw_of_nonpos {p : ℝ} (hp : p ≤ 0) :
    acceptProb equalRevenueLaw p = 1 := by
  unfold acceptProb equalRevenueLaw
  rw [map_measureReal_apply measurable_eqrev measurableSet_Ici]
  have : (fun u : ℝ => u⁻¹ - 1) ⁻¹' Ici p ∩ Ioc 0 1 = Ioc 0 1 := by
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_Ici, mem_Ioc]
    constructor
    · exact fun h => h.2
    · rintro ⟨hu0, hu1⟩
      refine ⟨?_, hu0, hu1⟩
      have : 1 ≤ u⁻¹ := one_le_inv₀ hu0 |>.2 hu1
      linarith
  rw [unitLaw_real, this, Real.volume_real_Ioc_of_le zero_le_one]
  ring

lemma acceptProb_cappedLaw {c v p : ℝ} (hc : 0 < c) (hp : 0 < p) (hpv : p ≤ v) :
    acceptProb (cappedLaw c v) p = c / (c + p) := by
  unfold acceptProb cappedLaw
  rw [map_measureReal_apply (measurable_capped c v) measurableSet_Ici]
  have : (fun u : ℝ => min v (c * (u⁻¹ - 1))) ⁻¹' Ici p ∩ Ioc 0 1 =
      Ioc 0 (c / (c + p)) ∩ Ioc 0 1 := by
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_Ici, mem_Ioc, le_min_iff]
    constructor
    · rintro ⟨⟨-, h⟩, hu0, hu1⟩
      refine ⟨⟨hu0, ?_⟩, hu0, hu1⟩
      rw [le_div_iff₀ (by linarith)]
      have h' : p + c ≤ c * u⁻¹ := by linarith
      calc u * (c + p) ≤ u * (c * u⁻¹) := by nlinarith
        _ = c := by field_simp
    · rintro ⟨⟨hu0, hu⟩, -, hu1⟩
      refine ⟨⟨hpv, ?_⟩, hu0, hu1⟩
      rw [le_div_iff₀ (by linarith)] at hu
      have : c + p ≤ c * u⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hu0]; linarith
      linarith
  rw [unitLaw_real, this, ← unitLaw_real, unitLaw_real_Ioc (by positivity)]
  · rw [div_le_one (by linarith)]; linarith

lemma acceptProb_cappedLaw_of_nonpos {c v p : ℝ} (hc : 0 < c) (hv : 0 ≤ v) (hp : p ≤ 0) :
    acceptProb (cappedLaw c v) p = 1 := by
  unfold acceptProb cappedLaw
  rw [map_measureReal_apply (measurable_capped c v) measurableSet_Ici]
  have : (fun u : ℝ => min v (c * (u⁻¹ - 1))) ⁻¹' Ici p ∩ Ioc 0 1 = Ioc 0 1 := by
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_Ici, mem_Ioc, le_min_iff]
    constructor
    · exact fun h => h.2
    · rintro ⟨hu0, hu1⟩
      refine ⟨⟨by linarith, ?_⟩, hu0, hu1⟩
      have : 1 ≤ u⁻¹ := one_le_inv₀ hu0 |>.2 hu1
      nlinarith
  rw [unitLaw_real, this, Real.volume_real_Ioc_of_le zero_le_one]
  ring

lemma acceptProb_cappedLaw_of_lt {c v p : ℝ} (hvp : v < p) :
    acceptProb (cappedLaw c v) p = 0 := by
  unfold acceptProb cappedLaw
  rw [map_measureReal_apply (measurable_capped c v) measurableSet_Ici]
  have : (fun u : ℝ => min v (c * (u⁻¹ - 1))) ⁻¹' Ici p = ∅ := by
    ext u
    simp only [mem_preimage, mem_Ici, le_min_iff, mem_empty_iff_false, iff_false, not_and]
    intro h; linarith
  rw [this, measureReal_empty]

lemma acceptProb_dirac_one {p : ℝ} : acceptProb (Measure.dirac 1) p = if p ≤ 1 then 1 else 0 := by
  unfold acceptProb
  rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Ici]
  split_ifs with h <;> simp [Set.indicator, h]

/-! ### Regularity -/

lemma concaveOn_min_affine (α β γ : ℝ) :
    ConcaveOn ℝ (Ioc 0 1) fun u : ℝ => min (α * u) (β - γ * u) := by
  refine ⟨convex_Ioc 0 1, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  apply le_min
  · nlinarith [mul_le_mul_of_nonneg_left (min_le_left (α * x) (β - γ * x)) ha,
      mul_le_mul_of_nonneg_left (min_le_left (α * y) (β - γ * y)) hb]
  · have e : β = a * β + b * β := by rw [← add_mul, hab, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left (min_le_right (α * x) (β - γ * x)) ha,
      mul_le_mul_of_nonneg_left (min_le_right (α * y) (β - γ * y)) hb]

lemma quantilePrice_eq_of_set_eq {μ : Measure ℝ} {u m : ℝ}
    (h : {x | u ≤ acceptProb μ x} = Iic m) : quantilePrice μ u = m := by
  rw [quantilePrice, h, csSup_Iic]

theorem isRegularLaw_cappedLaw {c v : ℝ} (hc : 0 < c) (hv : 0 < v) :
    IsRegularLaw (cappedLaw c v) where
  isProb := inferInstance
  nonneg := by
    have h := acceptProb_cappedLaw_of_nonpos hc hv.le (le_refl (0 : ℝ))
    have h2 := SingleItemPricing.real_Iio_eq_one_sub_acceptProb (μ := cappedLaw c v) 0
    rw [h, sub_self] at h2
    rw [measureReal_eq_zero_iff] at h2
    exact h2
  concave := by
    refine (concaveOn_min_affine v c c).congr fun u hu => ?_
    have hu0 : 0 < u := hu.1
    have hq : quantilePrice (cappedLaw c v) u = min v (c * (1 - u) / u) := by
      apply quantilePrice_eq_of_set_eq
      ext x
      simp only [mem_ofPred_eq, mem_Iic, le_min_iff]
      have hm : 0 ≤ c * (1 - u) / u := div_nonneg (mul_nonneg hc.le (by linarith [hu.2])) hu0.le
      rcases le_or_gt x 0 with hx | hx
      · rw [acceptProb_cappedLaw_of_nonpos hc hv.le hx]
        exact ⟨fun _ => ⟨by linarith, by linarith⟩, fun _ => hu.2⟩
      rcases le_or_gt x v with hxv | hxv
      · rw [acceptProb_cappedLaw hc hx hxv, le_div_iff₀ (by linarith),
          le_div_iff₀ hu0]
        constructor
        · intro h; exact ⟨hxv, by nlinarith⟩
        · intro h; nlinarith [h.2]
      · rw [acceptProb_cappedLaw_of_lt hxv]
        constructor
        · intro h; linarith
        · intro h; linarith [h.1]
    simp only [revenueCurve, hq]
    rw [mul_min_of_nonneg _ _ hu0.le]
    congr 1
    · ring
    · field_simp

theorem isRegularLaw_equalRevenueLaw : IsRegularLaw equalRevenueLaw where
  isProb := inferInstance
  nonneg := by
    have h := acceptProb_equalRevenueLaw_of_nonpos (le_refl (0 : ℝ))
    have h2 := SingleItemPricing.real_Iio_eq_one_sub_acceptProb (μ := equalRevenueLaw) 0
    rw [h, sub_self] at h2
    rw [measureReal_eq_zero_iff] at h2
    exact h2
  concave := by
    have hlin : ConcaveOn ℝ (Ioc 0 1) fun u : ℝ => 1 - u := by
      refine ⟨convex_Ioc 0 1, fun x _ y _ a b ha hb hab => ?_⟩
      simp only [smul_eq_mul]; nlinarith
    refine hlin.congr fun u hu => ?_
    have hu0 : 0 < u := hu.1
    have hq : quantilePrice equalRevenueLaw u = (1 - u) / u := by
      apply quantilePrice_eq_of_set_eq
      ext x
      simp only [mem_ofPred_eq, mem_Iic]
      have hm : 0 ≤ (1 - u) / u := div_nonneg (by linarith [hu.2]) hu0.le
      rcases le_or_gt x 0 with hx | hx
      · rw [acceptProb_equalRevenueLaw_of_nonpos hx]
        exact ⟨fun _ => by linarith, fun _ => hu.2⟩
      · rw [acceptProb_equalRevenueLaw hx, le_div_iff₀ (by linarith), le_div_iff₀ hu0]
        constructor <;> intro h <;> nlinarith
    simp only [revenueCurve, hq]
    field_simp

theorem isRegularLaw_dirac_one : IsRegularLaw (Measure.dirac (1 : ℝ)) where
  isProb := inferInstance
  nonneg := by
    rw [Measure.dirac_apply' _ measurableSet_Iio]
    simp [Set.indicator]
  concave := by
    have hlin : ConcaveOn ℝ (Ioc 0 1) fun u : ℝ => u := by
      refine ⟨convex_Ioc 0 1, fun x _ y _ a b ha hb hab => ?_⟩
      simp only [smul_eq_mul]; rfl
    refine hlin.congr fun u hu => ?_
    have hq : quantilePrice (Measure.dirac (1 : ℝ)) u = 1 := by
      apply quantilePrice_eq_of_set_eq
      ext x
      simp only [mem_ofPred_eq, mem_Iic, acceptProb_dirac_one]
      split_ifs with h
      · exact ⟨fun _ => h, fun _ => hu.2⟩
      · exact ⟨fun h' => by linarith [hu.1], fun h' => absurd h' h⟩
    simp only [revenueCurve, hq, mul_one]

/-! ### Refusal probabilities -/

theorem refuseProb_triLaw {v q : ℝ} (hv : 0 < v) (hq0 : 0 < q) (hq1 : q < 1) (p : ℝ) :
    refuseProb (triLaw v q) p = triRefuse v q p := by
  have hc : 0 < v * q / (1 - q) := div_pos (by positivity) (by linarith)
  rw [refuseProb, SingleItemPricing.real_Iio_eq_one_sub_acceptProb, triLaw]
  unfold triRefuse
  split_ifs with h1 h2
  · rw [acceptProb_cappedLaw_of_nonpos hc hv.le h1]; ring
  · rw [acceptProb_cappedLaw_of_lt h2]; ring
  · push Not at h1 h2
    rw [acceptProb_cappedLaw hc h1 h2]
    have : 1 - q ≠ 0 := by linarith
    field_simp
    ring

theorem acceptProb_triLaw_self {v q : ℝ} (hv : 0 < v) (hq0 : 0 < q) (hq1 : q < 1) :
    acceptProb (triLaw v q) v = q := by
  have hc : 0 < v * q / (1 - q) := div_pos (by positivity) (by linarith)
  rw [triLaw, acceptProb_cappedLaw hc hv le_rfl]
  have : 1 - q ≠ 0 := by linarith
  field_simp
  ring

theorem isRegularLaw_triLaw {v q : ℝ} (hv : 0 < v) (hq0 : 0 < q) (hq1 : q < 1) :
    IsRegularLaw (triLaw v q) :=
  isRegularLaw_cappedLaw (div_pos (by positivity) (by linarith)) hv

theorem refuseProb_equalRevenueLaw {p : ℝ} (hp : 0 < p) :
    refuseProb equalRevenueLaw p = p / (p + 1) := by
  rw [refuseProb, SingleItemPricing.real_Iio_eq_one_sub_acceptProb, acceptProb_equalRevenueLaw hp]
  field_simp; ring

theorem refuseProb_dirac_one {p : ℝ} (hp : 1 < p) : refuseProb (Measure.dirac (1 : ℝ)) p = 1 := by
  unfold refuseProb
  have := SingleItemPricing.real_Iio_eq_one_sub_acceptProb (μ := Measure.dirac (1 : ℝ)) p
  rw [acceptProb_dirac_one, ite_eq_right (by linarith)] at this
  linarith

end MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap
