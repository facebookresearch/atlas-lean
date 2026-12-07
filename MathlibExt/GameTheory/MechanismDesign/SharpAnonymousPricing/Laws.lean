/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.Statement

@[expose] public section

/-! # The special laws of JQ: `Tri(∞)` and triangular laws

Both laws are built as images of the uniform law on `[0, 1)` under their quantile functions, so
they are honest probability measures on `ℝ` with finite values (no value `∞`).

* `triInf` is `Tri(∞)` of JQ §2.5: `F(p) = p / (p + 1)` for `p ≥ 0`, revenue curve `r(q) = 1 - q`.
  It has unbounded support; `r(0) = 1` is a limit, attained by no finite price.
* `triLaw v q` (`v > 0`, `0 < q < 1`) is `Tri(v, q)` of JQ §2.5 (Alaei et al.):
  `F(p) = p(1 - q) / (p(1 - q) + v q)` on `[0, v]`, `F(p) = 1` for `p > v`; an atom of mass `q`
  sits at `v`.

We prove the left-continuous CDF values used by posted prices, and regularity of `Tri(∞)`. -/

open MeasureTheory Set Filter Topology

namespace MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing

/-- The uniform law on `[0, 1)`. -/
noncomputable def unitUniform : Measure ℝ := volume.restrict (Ico 0 1)

instance : IsProbabilityMeasure unitUniform :=
  ⟨by simp [unitUniform, Real.volume_Ico]⟩

/-- If `{u ∈ [0,1) : g u < p} = [0, c)` then the image law gives `Pr[x < p] = c`. -/
lemma map_unitUniform_real_Iio {g : ℝ → ℝ} (hg : Measurable g) {p c : ℝ} (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) (hset : ∀ u ∈ Ico (0 : ℝ) 1, g u < p ↔ u < c) :
    (unitUniform.map g).real (Iio p) = c := by
  rw [measureReal_def, Measure.map_apply hg measurableSet_Iio, unitUniform,
    Measure.restrict_apply (hg measurableSet_Iio)]
  have : g ⁻¹' Iio p ∩ Ico 0 1 = Ico 0 c := by
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_Iio, mem_Ico]
    constructor
    · rintro ⟨h, h0, h1⟩
      exact ⟨h0, (hset u ⟨h0, h1⟩).mp h⟩
    · rintro ⟨h0, h⟩
      have h1 : u < 1 := lt_of_lt_of_le h hc1
      exact ⟨(hset u ⟨h0, h1⟩).mpr h, h0, h1⟩
  rw [this, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal hc0]

/-! ## `Tri(∞)` -/

/-- Quantile function of `Tri(∞)`: `u ↦ u / (1 - u)`. -/
noncomputable def triInfQuantile (u : ℝ) : ℝ := u / (1 - u)

lemma measurable_triInfQuantile : Measurable triInfQuantile :=
  measurable_id.div (measurable_const.sub measurable_id)

/-- `Tri(∞)`: `F(p) = p / (p + 1)`. -/
noncomputable def triInf : Measure ℝ := unitUniform.map triInfQuantile

instance : IsProbabilityMeasure triInf := by unfold triInf; infer_instance

/-- `Pr_{Tri(∞)}[x < p] = p / (p + 1)` for `p ≥ 0`. -/
theorem triInf_leftCDF {p : ℝ} (hp : 0 ≤ p) : leftCDF triInf p = p / (p + 1) := by
  unfold leftCDF triInf
  refine map_unitUniform_real_Iio measurable_triInfQuantile (by positivity)
    ((div_le_one (by linarith)).mpr (by linarith)) (fun u hu => ?_)
  have h1 : 0 < 1 - u := by linarith [hu.2]
  unfold triInfQuantile
  rw [div_lt_iff₀ h1, lt_div_iff₀ (by linarith)]
  constructor <;> intro h <;> nlinarith

/-- For `p ≥ 0`, the shifted equal-revenue law `triInf` satisfies `triInf.real (Ici p) = 1 / (p
+ 1)`. -/
lemma triInf_real_Ici {p : ℝ} (hp : 0 ≤ p) : triInf.real (Ici p) = 1 / (p + 1) := by
  rw [← compl_Iio, measureReal_compl measurableSet_Iio, probReal_univ]
  have := triInf_leftCDF hp
  unfold leftCDF at this
  rw [this]; field_simp; ring

/-- The law `triInf` puts zero measure on `(-∞, 0)`. -/
lemma triInf_nonneg : triInf (Iio 0) = 0 := by
  have h := triInf_leftCDF (le_refl (0 : ℝ))
  unfold leftCDF at h
  rw [measureReal_def] at h
  simp only [zero_add, div_one] at h
  exact (ENNReal.toReal_eq_zero_iff _).mp h |>.resolve_right (measure_ne_top _ _)

/-- The law `triInf` is a valid nonnegative probability value law (`IsValueLaw triInf`). -/
theorem isValueLaw_triInf : IsValueLaw triInf := ⟨inferInstance, triInf_nonneg⟩

/-- The quantile price of `Tri(∞)` at `q ∈ (0, 1]` is `(1 - q) / q`. -/
lemma triInf_quantilePrice {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    quantilePrice triInf q = (1 - q) / q := by
  unfold quantilePrice
  have hset : {p : ℝ | 0 ≤ p ∧ leftCDF triInf p ≤ 1 - q} = Icc 0 ((1 - q) / q) := by
    ext p
    simp only [mem_ofPred_eq, mem_Icc]
    constructor
    · rintro ⟨hp, h⟩
      rw [triInf_leftCDF hp, div_le_iff₀ (by linarith)] at h
      refine ⟨hp, (le_div_iff₀ hq0).mpr (by nlinarith)⟩
    · rintro ⟨hp, h⟩
      refine ⟨hp, ?_⟩
      rw [triInf_leftCDF hp, div_le_iff₀ (by linarith)]
      rw [le_div_iff₀ hq0] at h
      nlinarith
  rw [hset, csSup_Icc (div_nonneg (by linarith) hq0.le)]

/-- As `p → ∞`, posted-price revenue `p * (1 - leftCDF triInf p)` under `triInf` tends to `1`. -/
lemma triInf_tendsto : Tendsto (fun p => p * (1 - leftCDF triInf p)) atTop (𝓝 1) := by
  have heq : (fun p : ℝ => p * (1 - leftCDF triInf p)) =ᶠ[atTop] fun p => 1 - 1 / (p + 1) := by
    filter_upwards [eventually_ge_atTop 0] with p hp
    rw [triInf_leftCDF hp]; field_simp; ring
  rw [tendsto_congr' heq]
  have : Tendsto (fun p : ℝ => 1 / (p + 1)) atTop (𝓝 0) := by
    simp only [one_div]
    exact (tendsto_atTop_add_const_right atTop 1 tendsto_id).inv_tendsto_atTop
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub this

/-- The revenue curve of `Tri(∞)` is `r(q) = 1 - q` on `[0, 1]`. -/
theorem triInf_revenueCurve {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) : revenueCurve triInf q = 1 - q := by
  unfold revenueCurve
  by_cases h0 : q = 0
  · subst h0; simp [triInf_tendsto.limUnder_eq]
  · simp only [h0, ↓reduceIte]
    rw [triInf_quantilePrice (lt_of_le_of_ne hq.1 (Ne.symm h0)) hq.2]
    field_simp

/-- `Tri(∞)` is regular. -/
theorem isRegular_triInf : IsRegular triInf := by
  refine ⟨isValueLaw_triInf, ?_, ?_, ?_⟩
  · rw [triInf_revenueCurve ⟨le_refl 0, zero_le_one⟩, sub_zero]; exact triInf_tendsto
  · exact ((continuous_const.sub continuous_id).continuousOn).congr
      (fun q hq => triInf_revenueCurve hq)
  · refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
    have hxy : a • x + b • y ∈ Icc (0 : ℝ) 1 := convex_Icc 0 1 hx hy ha hb hab
    rw [triInf_revenueCurve hx, triInf_revenueCurve hy, triInf_revenueCurve hxy]
    simp only [smul_eq_mul]
    have : b = 1 - a := by linarith
    subst this; nlinarith

/-! ## Triangular laws `Tri(v, q)` -/

/-- Quantile function of `Tri(v, q)`. -/
noncomputable def triQuantile (v q u : ℝ) : ℝ :=
  if u < 1 - q then u * v * q / ((1 - q) * (1 - u)) else v

lemma measurable_triQuantile (v q : ℝ) : Measurable (triQuantile v q) := by
  unfold triQuantile
  refine Measurable.ite measurableSet_Iio ?_ measurable_const
  exact ((measurable_id.mul_const _).mul_const _).div
    (measurable_const.mul (measurable_const.sub measurable_id))

/-- `Tri(v, q)`. -/
noncomputable def triLaw (v q : ℝ) : Measure ℝ := unitUniform.map (triQuantile v q)

instance (v q : ℝ) : IsProbabilityMeasure (triLaw v q) := by unfold triLaw; infer_instance

/-- For `v > 0`, `q > 0` and `0 ≤ u < 1 - q`, the triangular quantile function lies strictly
below `v`. -/
lemma triQuantile_lt {v q u : ℝ} (hv : 0 < v) (hq0 : 0 < q) (hu0 : 0 ≤ u) (hu : u < 1 - q) :
    u * v * q / ((1 - q) * (1 - u)) < v := by
  have h1 : 0 < (1 - q) * (1 - u) := mul_pos (by linarith) (by linarith)
  rw [div_lt_iff₀ h1]
  nlinarith [mul_pos hv hq0]

/-- `Pr_{Tri(v,q)}[x < p] = p(1 - q) / (p(1 - q) + v q)` for `0 ≤ p ≤ v`. -/
theorem triLaw_leftCDF {v q p : ℝ} (hv : 0 < v) (hq0 : 0 < q) (hq1 : q < 1) (hp0 : 0 ≤ p)
    (hpv : p ≤ v) : leftCDF (triLaw v q) p = p * (1 - q) / (p * (1 - q) + v * q) := by
  have hd : 0 < p * (1 - q) + v * q := by nlinarith [mul_pos hv hq0]
  have hc1 : p * (1 - q) / (p * (1 - q) + v * q) ≤ 1 - q := by
    rw [div_le_iff₀ hd]
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hpv) hq0.le) (by linarith : (0:ℝ) ≤ 1 - q)]
  unfold leftCDF triLaw
  refine map_unitUniform_real_Iio (measurable_triQuantile v q)
    (div_nonneg (by nlinarith) hd.le) (by linarith) (fun u hu => ?_)
  unfold triQuantile
  split_ifs with h
  · have h1 : 0 < (1 - q) * (1 - u) := mul_pos (by linarith) (by linarith [hu.2])
    rw [div_lt_iff₀ h1, lt_div_iff₀ hd]
    constructor <;> intro hh <;> nlinarith
  · constructor
    · intro hh; linarith
    · intro hh; exact absurd (lt_of_lt_of_le hh hc1) h

/-- `Pr_{Tri(v,q)}[x < p] = 1` for `p > v`. -/
theorem triLaw_leftCDF_of_lt {v q p : ℝ} (hv : 0 < v) (hq0 : 0 < q) (hvp : v < p) :
    leftCDF (triLaw v q) p = 1 := by
  unfold leftCDF triLaw
  refine map_unitUniform_real_Iio (measurable_triQuantile v q) zero_le_one le_rfl
    (fun u hu => ?_)
  refine ⟨fun _ => hu.2, fun _ => ?_⟩
  unfold triQuantile
  split_ifs with h
  · exact lt_trans (triQuantile_lt hv hq0 hu.1 h) hvp
  · exact hvp

/-- `Pr_{Tri(v,q)}[x < v] = 1 - q`. -/
lemma triLaw_leftCDF_self {v q : ℝ} (hv : 0 < v) (hq0 : 0 < q) (hq1 : q < 1) :
    leftCDF (triLaw v q) v = 1 - q := by
  rw [triLaw_leftCDF hv hq0 hq1 hv.le le_rfl]
  have : v * (1 - q) + v * q = v := by ring
  rw [this]; field_simp

/-- `Pr_{Tri(v,q)}[x ≥ v] = q`: the atom at `v`. -/
lemma triLaw_real_Ici_self {v q : ℝ} (hv : 0 < v) (hq0 : 0 < q) (hq1 : q < 1) :
    (triLaw v q).real (Ici v) = q := by
  rw [← compl_Iio, measureReal_compl measurableSet_Iio, probReal_univ]
  have := triLaw_leftCDF_self hv hq0 hq1
  unfold leftCDF at this
  rw [this]; ring

/-- For `v > 0` and `q ∈ (0, 1)`, `triLaw v q` puts zero measure on `(-∞, 0)`. -/
lemma triLaw_nonneg {v q : ℝ} (hv : 0 < v) (hq0 : 0 < q) (hq1 : q < 1) :
    triLaw v q (Iio 0) = 0 := by
  have h := triLaw_leftCDF hv hq0 hq1 le_rfl hv.le
  unfold leftCDF at h
  rw [measureReal_def] at h
  simp only [zero_mul, zero_add, zero_div] at h
  exact (ENNReal.toReal_eq_zero_iff _).mp h |>.resolve_right (measure_ne_top _ _)

/-- For `v > 0` and `q ∈ (0, 1)`, `triLaw v q` is a valid value law (`IsValueLaw`). -/
theorem isValueLaw_triLaw {v q : ℝ} (hv : 0 < v) (hq0 : 0 < q) (hq1 : q < 1) :
    IsValueLaw (triLaw v q) := ⟨inferInstance, triLaw_nonneg hv hq0 hq1⟩

/-! ### Regularity of `Tri(v, q)`: its revenue curve is a triangle -/

lemma triLaw_quantilePrice_of_le {v q x : ℝ} (hv : 0 < v) (hq0 : 0 < q) (hq1 : q < 1)
    (hx0 : 0 < x) (hxq : x ≤ q) : quantilePrice (triLaw v q) x = v := by
  unfold quantilePrice
  have hset : {p : ℝ | 0 ≤ p ∧ leftCDF (triLaw v q) p ≤ 1 - x} = Icc 0 v := by
    ext p
    simp only [mem_ofPred_eq, mem_Icc]
    constructor
    · rintro ⟨hp, h⟩
      refine ⟨hp, ?_⟩
      by_contra hpv
      rw [triLaw_leftCDF_of_lt hv hq0 (not_le.mp hpv)] at h
      linarith
    · rintro ⟨hp, hpv⟩
      refine ⟨hp, ?_⟩
      have hd : 0 < p * (1 - q) + v * q := by nlinarith [mul_pos hv hq0]
      rw [triLaw_leftCDF hv hq0 hq1 hp hpv, div_le_iff₀ hd]
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hpv) hq0.le)
        (by linarith : (0:ℝ) ≤ 1 - q), mul_nonneg (sub_nonneg.mpr hxq) hd.le]
  rw [hset, csSup_Icc hv.le]

/-- For `v > 0`, `q ∈ (0, 1)` and `x ∈ [q, 1]`, computes `quantilePrice (triLaw v q) x`. -/
lemma triLaw_quantilePrice_of_ge {v q x : ℝ} (hv : 0 < v) (hq0 : 0 < q) (hq1 : q < 1)
    (hqx : q ≤ x) (hx1 : x ≤ 1) :
    quantilePrice (triLaw v q) x = v * q * (1 - x) / ((1 - q) * x) := by
  have hx0 : 0 < x := lt_of_lt_of_le hq0 hqx
  have hden : 0 < (1 - q) * x := mul_pos (by linarith) hx0
  have hcv : v * q * (1 - x) / ((1 - q) * x) ≤ v := by
    rw [div_le_iff₀ hden]
    nlinarith [mul_nonneg hv.le (sub_nonneg.mpr hqx)]
  have hc0 : 0 ≤ v * q * (1 - x) / ((1 - q) * x) :=
    div_nonneg (mul_nonneg (mul_nonneg hv.le hq0.le) (by linarith)) hden.le
  unfold quantilePrice
  have hset : {p : ℝ | 0 ≤ p ∧ leftCDF (triLaw v q) p ≤ 1 - x} =
      Icc 0 (v * q * (1 - x) / ((1 - q) * x)) := by
    ext p
    simp only [mem_ofPred_eq, mem_Icc]
    constructor
    · rintro ⟨hp, h⟩
      refine ⟨hp, ?_⟩
      by_cases hpv : p ≤ v
      · have hd : 0 < p * (1 - q) + v * q := by nlinarith [mul_pos hv hq0]
        rw [triLaw_leftCDF hv hq0 hq1 hp hpv, div_le_iff₀ hd] at h
        rw [le_div_iff₀ hden]
        nlinarith
      · rw [triLaw_leftCDF_of_lt hv hq0 (not_le.mp hpv)] at h
        linarith
    · rintro ⟨hp, hpc⟩
      refine ⟨hp, ?_⟩
      have hpv : p ≤ v := le_trans hpc hcv
      have hd : 0 < p * (1 - q) + v * q := by nlinarith [mul_pos hv hq0]
      rw [triLaw_leftCDF hv hq0 hq1 hp hpv, div_le_iff₀ hd]
      rw [le_div_iff₀ hden] at hpc
      nlinarith
  rw [hset, csSup_Icc hc0]

/-- For `v > 0` and `q > 0`, posted-price revenue under `triLaw v q` tends to `0` as `p → ∞`. -/
lemma triLaw_tendsto {v q : ℝ} (hv : 0 < v) (hq0 : 0 < q) :
    Tendsto (fun p => p * (1 - leftCDF (triLaw v q) p)) atTop (𝓝 0) := by
  have heq : (fun p : ℝ => p * (1 - leftCDF (triLaw v q) p)) =ᶠ[atTop] fun _ => 0 := by
    filter_upwards [eventually_gt_atTop v] with p hp
    rw [triLaw_leftCDF_of_lt hv hq0 hp]; ring
  rw [tendsto_congr' heq]; exact tendsto_const_nhds

/-- The revenue curve of `Tri(v, q)` is the triangle `min (v x) (v q (1 - x) / (1 - q))`. -/
theorem triLaw_revenueCurve {v q x : ℝ} (hv : 0 < v) (hq0 : 0 < q) (hq1 : q < 1)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    revenueCurve (triLaw v q) x = min (v * x) (v * q * (1 - x) / (1 - q)) := by
  have h1q : 0 < 1 - q := by linarith
  unfold revenueCurve
  by_cases h0 : x = 0
  · subst h0
    simp only [↓reduceIte, (triLaw_tendsto hv hq0).limUnder_eq, mul_zero, sub_zero]
    exact (min_eq_left (div_nonneg (by nlinarith) h1q.le)).symm
  · simp only [h0, ↓reduceIte]
    have hx0 : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm h0)
    by_cases hxq : x ≤ q
    · rw [triLaw_quantilePrice_of_le hv hq0 hq1 hx0 hxq, mul_comm, min_eq_left]
      rw [le_div_iff₀ h1q]
      nlinarith [mul_nonneg hv.le (sub_nonneg.mpr hxq)]
    · have hqx : q ≤ x := (not_le.mp hxq).le
      rw [triLaw_quantilePrice_of_ge hv hq0 hq1 hqx hx.2, min_eq_right]
      · field_simp
      · rw [div_le_iff₀ h1q]
        nlinarith [mul_nonneg hv.le (sub_nonneg.mpr hqx)]

/-- `Tri(v, q)` is regular. -/
theorem isRegular_triLaw {v q : ℝ} (hv : 0 < v) (hq0 : 0 < q) (hq1 : q < 1) :
    IsRegular (triLaw v q) := by
  have h1q : 0 < 1 - q := by linarith
  have hr := fun x (hx : x ∈ Icc (0 : ℝ) 1) => triLaw_revenueCurve hv hq0 hq1 hx
  refine ⟨isValueLaw_triLaw hv hq0 hq1, ?_, ?_, ?_⟩
  · rw [hr 0 ⟨le_rfl, zero_le_one⟩, mul_zero, sub_zero,
      min_eq_left (div_nonneg (by nlinarith) h1q.le)]
    exact triLaw_tendsto hv hq0
  · refine ContinuousOn.congr (Continuous.continuousOn (by fun_prop)) hr
  · refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
    have hxy : a • x + b • y ∈ Icc (0 : ℝ) 1 := convex_Icc 0 1 hx hy ha hb hab
    rw [hr x hx, hr y hy, hr _ hxy]
    simp only [smul_eq_mul]
    have hb' : b = 1 - a := by linarith
    subst hb'
    refine le_min ?_ ?_
    · nlinarith [mul_le_mul_of_nonneg_left (min_le_left (v * x) (v * q * (1 - x) / (1 - q))) ha,
        mul_le_mul_of_nonneg_left (min_le_left (v * y) (v * q * (1 - y) / (1 - q))) hb]
    · have e : v * q * (1 - (a * x + (1 - a) * y)) / (1 - q) =
          a * (v * q * (1 - x) / (1 - q)) + (1 - a) * (v * q * (1 - y) / (1 - q)) := by
        field_simp; ring
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_left (min_le_right (v * x) (v * q * (1 - x) / (1 - q))) ha,
        mul_le_mul_of_nonneg_left (min_le_right (v * y) (v * q * (1 - y) / (1 - q))) hb]

end MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing
