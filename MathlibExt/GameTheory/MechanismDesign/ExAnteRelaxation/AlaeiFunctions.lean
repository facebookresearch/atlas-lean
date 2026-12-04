/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

/-! # The functions `V` and `Q` of Alaei et al. and the constant `ρ`

Alaei, Hartline, Niazadeh, Pountourakis and Yuan (*Games Econ. Behav.* 118 (2019) 494–510;
arXiv:1507.02615, Theorem 1.1) identify the worst-case ratio of the ex ante relaxation to the
optimal anonymous price as `ρ = 1 + V(Q⁻¹(1))`, where for `p > 1`

`V p = p log (p² / (p² - 1))`,   `Q p = ∫_p^∞ -V'(v) / v dv`.

This file defines `V` (`alaeiV`), its derivative (`alaeiDeriv`), the density `-V'(v)/v`
(`alaeiDensity`) and `Q` (`alaeiQ`, a Lebesgue integral over `(p, ∞)`), and proves the facts
the analysis uses: `V` and `Q` are positive, continuous and strictly decreasing on `(1, ∞)`,
`V` maps `(1, ∞)` onto `(0, ∞)`, `Q p → 0` as `p → ∞`, `Q' = V'/p`, and `Q` takes the value `1`
at exactly one point `alaeiThreshold ∈ (1, 2)`. The constant is `alaeiRho = 1 + V(alaeiThreshold)`.

`ρ` is recorded only by this defining formula; nothing here relates it to `e`.

The bounds behind the analysis are elementary: with `x = 1/(p² - 1)`,
`1/p² ≤ log (p²/(p² - 1)) ≤ x`, so `-V' = 2x - log(1 + x) ∈ [x, 2x]` and the density lies between
`1/(v (v² - 1))` and `2/(v (v² - 1))`, whose integral over `(p, ∞)` is `log (p²/(p² - 1))`.
-/

namespace MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation

open Real Set MeasureTheory Filter Topology

/-- `V p = p log (p² / (p² - 1))` (Alaei et al. 2019, Theorem 1.1). -/
noncomputable def alaeiV (p : ℝ) : ℝ := p * log (p ^ 2 / (p ^ 2 - 1))

/-- The derivative of `V`: `log (p² / (p² - 1)) - 2 / (p² - 1)`. -/
noncomputable def alaeiDeriv (p : ℝ) : ℝ := log (p ^ 2 / (p ^ 2 - 1)) - 2 / (p ^ 2 - 1)

/-- The density `-V'(v) / v` integrated in `Q`. -/
noncomputable def alaeiDensity (v : ℝ) : ℝ := -alaeiDeriv v / v

/-- `Q p = ∫_p^∞ -V'(v)/v dv` (Alaei et al. 2019, Theorem 1.1). -/
noncomputable def alaeiQ (p : ℝ) : ℝ := ∫ v in Ioi p, alaeiDensity v

section Basic

variable {p : ℝ}

theorem sq_sub_one_pos (hp : 1 < p) : 0 < p ^ 2 - 1 := by nlinarith

theorem one_lt_ratio (hp : 1 < p) : 1 < p ^ 2 / (p ^ 2 - 1) := by
  rw [one_lt_div (sq_sub_one_pos hp)]; linarith

theorem log_ratio_le (hp : 1 < p) : log (p ^ 2 / (p ^ 2 - 1)) ≤ 1 / (p ^ 2 - 1) := by
  have h := log_le_sub_one_of_pos (lt_trans zero_lt_one (one_lt_ratio hp))
  have hd := (sq_sub_one_pos hp).ne'
  have : p ^ 2 / (p ^ 2 - 1) - 1 = 1 / (p ^ 2 - 1) := by field_simp; ring
  linarith

theorem log_ratio_ge (hp : 1 < p) : 1 / p ^ 2 ≤ log (p ^ 2 / (p ^ 2 - 1)) := by
  have h := one_sub_inv_le_log_of_pos (lt_trans zero_lt_one (one_lt_ratio hp))
  have hd := (sq_sub_one_pos hp).ne'
  have hp0 : p ^ 2 ≠ 0 := by positivity
  have : 1 - (p ^ 2 / (p ^ 2 - 1))⁻¹ = 1 / p ^ 2 := by field_simp; ring
  linarith

theorem log_ratio_pos (hp : 1 < p) : 0 < log (p ^ 2 / (p ^ 2 - 1)) := log_pos (one_lt_ratio hp)

theorem alaeiV_pos (hp : 1 < p) : 0 < alaeiV p := mul_pos (by linarith) (log_ratio_pos hp)

theorem alaeiV_le (hp : 1 < p) : alaeiV p ≤ p / (p ^ 2 - 1) := by
  have := mul_le_mul_of_nonneg_left (log_ratio_le hp) (show 0 ≤ p by linarith)
  unfold alaeiV; rw [mul_one_div] at this; exact this

theorem log_ratio_le_alaeiV (hp : 1 < p) : log (p ^ 2 / (p ^ 2 - 1)) ≤ alaeiV p := by
  unfold alaeiV
  have := log_ratio_pos hp
  nlinarith

theorem hasDerivAt_alaeiV (hp : 1 < p) : HasDerivAt alaeiV (alaeiDeriv p) p := by
  have hd : p ^ 2 - 1 ≠ 0 := (sq_sub_one_pos hp).ne'
  have hp0 : p ≠ 0 := by linarith
  have hq : HasDerivAt (fun x : ℝ => x ^ 2 / (x ^ 2 - 1))
      ((2 * p * (p ^ 2 - 1) - p ^ 2 * (2 * p)) / (p ^ 2 - 1) ^ 2) p := by
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * p) p := by
      simpa using hasDerivAt_pow 2 p
    exact h1.div (h1.sub_const 1) hd
  have hlog := hq.log (div_pos (by positivity) (sq_sub_one_pos hp)).ne'
  have hV : HasDerivAt (fun x : ℝ => x * log (x ^ 2 / (x ^ 2 - 1)))
      (1 * log (p ^ 2 / (p ^ 2 - 1)) + p * ((2 * p * (p ^ 2 - 1) - p ^ 2 * (2 * p)) /
        (p ^ 2 - 1) ^ 2 / (p ^ 2 / (p ^ 2 - 1)))) p := (hasDerivAt_id' p).mul hlog
  unfold alaeiV alaeiDeriv
  convert hV using 1
  have hp2 : p ^ 2 ≠ 0 := by positivity
  field_simp
  ring

theorem alaeiDeriv_le (hp : 1 < p) : alaeiDeriv p ≤ -(1 / (p ^ 2 - 1)) := by
  unfold alaeiDeriv
  have := log_ratio_le hp
  have : 2 / (p ^ 2 - 1) = 2 * (1 / (p ^ 2 - 1)) := by ring
  linarith

theorem alaeiDeriv_neg (hp : 1 < p) : alaeiDeriv p < 0 := by
  have := alaeiDeriv_le hp
  have : 0 < 1 / (p ^ 2 - 1) := by have := sq_sub_one_pos hp; positivity
  linarith

theorem alaeiDeriv_ge (hp : 1 < p) : -(2 / (p ^ 2 - 1)) ≤ alaeiDeriv p := by
  unfold alaeiDeriv; linarith [log_ratio_pos hp]

theorem alaeiDensity_pos (hp : 1 < p) : 0 < alaeiDensity p :=
  div_pos (neg_pos.2 (alaeiDeriv_neg hp)) (by linarith)

theorem alaeiDensity_le (hp : 1 < p) : alaeiDensity p ≤ 2 / (p * (p ^ 2 - 1)) := by
  unfold alaeiDensity
  rw [div_le_div_iff₀ (by linarith) (mul_pos (by linarith) (sq_sub_one_pos hp))]
  have h := alaeiDeriv_ge hp
  have hd := sq_sub_one_pos hp
  have e : 2 / (p ^ 2 - 1) * (p ^ 2 - 1) = 2 := by field_simp
  nlinarith [mul_le_mul_of_nonneg_right h hd.le]

theorem alaeiDensity_ge (hp : 1 < p) : 1 / (p * (p ^ 2 - 1)) ≤ alaeiDensity p := by
  unfold alaeiDensity
  rw [div_le_div_iff₀ (mul_pos (by linarith) (sq_sub_one_pos hp)) (by linarith)]
  have h := alaeiDeriv_le hp
  have hd := sq_sub_one_pos hp
  have e : 1 / (p ^ 2 - 1) * (p ^ 2 - 1) = 1 := by field_simp
  nlinarith [mul_le_mul_of_nonneg_right h hd.le]

theorem continuousAt_alaeiDeriv (hp : 1 < p) : ContinuousAt alaeiDeriv p := by
  have hd : p ^ 2 - 1 ≠ 0 := (sq_sub_one_pos hp).ne'
  unfold alaeiDeriv
  refine ContinuousAt.sub ?_ ?_
  · exact ((continuousAt_id.pow 2).div ((continuousAt_id.pow 2).sub continuousAt_const)
      (by simpa using hd)).log (by simpa using (div_pos (by positivity) (sq_sub_one_pos hp)).ne')
  · exact continuousAt_const.div ((continuousAt_id.pow 2).sub continuousAt_const)
      (by simpa using hd)

theorem continuousOn_alaeiDensity : ContinuousOn alaeiDensity (Ioi 1) := fun x hx =>
  ((continuousAt_alaeiDeriv hx).neg.div continuousAt_id
    (by simp only [id]; linarith [mem_Ioi.1 hx])).continuousWithinAt

theorem continuousOn_alaeiV : ContinuousOn alaeiV (Ioi 1) := fun _ hx =>
  (hasDerivAt_alaeiV hx).continuousAt.continuousWithinAt

theorem strictAntiOn_alaeiV : StrictAntiOn alaeiV (Ioi 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 1) continuousOn_alaeiV fun x hx => ?_
  rw [interior_Ioi] at hx
  rw [(hasDerivAt_alaeiV hx).deriv]
  exact alaeiDeriv_neg hx

end Basic

/-! ### The majorant `2 / (v (v² - 1))` and its primitive -/

/- The primitive `log ((v² - 1) / v²)` of `2 / (v (v² - 1))`. -/
private theorem hasDerivAt_logPrim {v : ℝ} (hv : 1 < v) :
    HasDerivAt (fun x : ℝ => log ((x ^ 2 - 1) / x ^ 2)) (2 / (v * (v ^ 2 - 1))) v := by
  have hd : v ^ 2 - 1 ≠ 0 := (sq_sub_one_pos hv).ne'
  have hv0 : v ≠ 0 := by linarith
  have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * v) v := by simpa using hasDerivAt_pow 2 v
  have hq : HasDerivAt (fun x : ℝ => (x ^ 2 - 1) / x ^ 2)
      ((2 * v * v ^ 2 - (v ^ 2 - 1) * (2 * v)) / (v ^ 2) ^ 2) v :=
    (h1.sub_const 1).div h1 (by positivity)
  have hlog := hq.log (div_pos (sq_sub_one_pos hv) (by positivity)).ne'
  convert hlog using 1
  field_simp
  ring

private theorem tendsto_logPrim :
    Tendsto (fun x : ℝ => log ((x ^ 2 - 1) / x ^ 2)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => 1 - (x ^ 2)⁻¹) atTop (𝓝 1) := by
    have := (tendsto_pow_atTop (α := ℝ) (n := 2) two_ne_zero).inv_tendsto_atTop
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub this
  have h2 : Tendsto (fun x : ℝ => log (1 - (x ^ 2)⁻¹)) atTop (𝓝 0) := by
    have := (continuousAt_log one_ne_zero).tendsto.comp h1
    rw [log_one] at this
    exact this
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  congr 1
  have : x ^ 2 ≠ 0 := by positivity
  field_simp

theorem integrableOn_majorant {p : ℝ} (hp : 1 < p) :
    IntegrableOn (fun v => 2 / (v * (v ^ 2 - 1))) (Ioi p) :=
  integrableOn_Ioi_deriv_of_nonneg (hasDerivAt_logPrim hp).continuousAt.continuousWithinAt
    (fun x hx => hasDerivAt_logPrim (lt_trans hp hx))
    (fun x hx => by
      have hx1 : 1 < x := lt_trans hp hx
      have := sq_sub_one_pos hx1
      have : 0 < x := by linarith
      positivity) tendsto_logPrim

theorem integral_majorant {p : ℝ} (hp : 1 < p) :
    ∫ v in Ioi p, 2 / (v * (v ^ 2 - 1)) = log (p ^ 2 / (p ^ 2 - 1)) := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg (hasDerivAt_logPrim hp).continuousAt.continuousWithinAt
    (fun x hx => hasDerivAt_logPrim (lt_trans hp hx))
    (fun x hx => by
      have hx1 : 1 < x := lt_trans hp hx
      have := sq_sub_one_pos hx1
      have : 0 < x := by linarith
      positivity) tendsto_logPrim]
  have hd := sq_sub_one_pos hp
  have hp0 : p ^ 2 ≠ 0 := by positivity
  rw [zero_sub, ← log_inv, inv_div]

/-! ### `Q` -/

section Q

variable {p : ℝ}

theorem integrableOn_alaeiDensity (hp : 1 < p) : IntegrableOn alaeiDensity (Ioi p) := by
  refine (integrableOn_majorant hp).mono' ?_ ?_
  · exact (continuousOn_alaeiDensity.mono fun x hx => lt_trans hp hx).aestronglyMeasurable
      measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv1 : 1 < v := lt_trans hp hv
    rw [Real.norm_eq_abs, abs_of_pos (alaeiDensity_pos hv1)]
    exact alaeiDensity_le hv1

theorem alaeiQ_le (hp : 1 < p) : alaeiQ p ≤ log (p ^ 2 / (p ^ 2 - 1)) := by
  rw [← integral_majorant hp]
  refine setIntegral_mono_on (integrableOn_alaeiDensity hp) (integrableOn_majorant hp)
    measurableSet_Ioi fun v hv => alaeiDensity_le (lt_trans hp hv)

theorem half_log_le_alaeiQ (hp : 1 < p) : log (p ^ 2 / (p ^ 2 - 1)) / 2 ≤ alaeiQ p := by
  rw [← integral_majorant hp, ← integral_div]
  refine setIntegral_mono_on ((integrableOn_majorant hp).div_const 2)
    (integrableOn_alaeiDensity hp) measurableSet_Ioi fun v hv => ?_
  have hv1 : 1 < v := lt_trans hp hv
  have := alaeiDensity_ge hv1
  have e : 2 / (v * (v ^ 2 - 1)) / 2 = 1 / (v * (v ^ 2 - 1)) := by ring
  rw [e]; exact this

theorem alaeiQ_pos (hp : 1 < p) : 0 < alaeiQ p :=
  lt_of_lt_of_le (div_pos (log_ratio_pos hp) two_pos) (half_log_le_alaeiQ hp)

/-- **Increments of `Q`.** For `1 < p ≤ p'`, `Q p - Q p' = ∫_p^{p'} -V'(v)/v dv`. -/
theorem alaeiQ_sub {p' : ℝ} (hp : 1 < p) (hpp : p ≤ p') :
    alaeiQ p - alaeiQ p' = ∫ v in p..p', alaeiDensity v := by
  unfold alaeiQ
  rw [← Ioc_union_Ioi_eq_Ioi hpp, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    ((integrableOn_alaeiDensity hp).mono_set (Ioc_subset_Ioi_self))
    ((integrableOn_alaeiDensity hp).mono_set (Ioi_subset_Ioi hpp)),
    intervalIntegral.integral_of_le hpp]
  ring

theorem intervalIntegrable_alaeiDensity {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    IntervalIntegrable alaeiDensity volume a b := by
  refine ContinuousOn.intervalIntegrable (continuousOn_alaeiDensity.mono fun x hx => ?_)
  rcases le_total a b with h | h
  · rw [uIcc_of_le h] at hx; exact lt_of_lt_of_le ha hx.1
  · rw [uIcc_of_ge h] at hx; exact lt_of_lt_of_le hb hx.1

/-- **`Q' = V'/p`.** -/
theorem hasDerivAt_alaeiQ (hp : 1 < p) : HasDerivAt alaeiQ (-alaeiDensity p) p := by
  have hint : HasDerivAt (fun x => ∫ v in p..x, alaeiDensity v) (alaeiDensity p) p :=
    intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_alaeiDensity hp hp)
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi continuousOn_alaeiDensity p hp)
      (continuousOn_alaeiDensity.continuousAt (Ioi_mem_nhds hp))
  have h := hint.const_sub (alaeiQ p)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hp] with x hx
  rcases le_total p x with hpx | hxp
  · have := alaeiQ_sub hp hpx; linarith
  · have := alaeiQ_sub hx hxp
    rw [intervalIntegral.integral_symm]; linarith

theorem alaeiQ_deriv_eq : -alaeiDensity p = alaeiDeriv p / p := by
  unfold alaeiDensity; ring

theorem continuousOn_alaeiQ : ContinuousOn alaeiQ (Ioi 1) := fun _ hx =>
  (hasDerivAt_alaeiQ hx).continuousAt.continuousWithinAt

theorem strictAntiOn_alaeiQ : StrictAntiOn alaeiQ (Ioi 1) := by
  intro x hx y hy hxy
  have := alaeiQ_sub hx hxy.le
  have hpos : 0 < ∫ v in x..y, alaeiDensity v :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (intervalIntegrable_alaeiDensity hx hy)
      (fun v hv => alaeiDensity_pos (lt_trans hx hv.1)) hxy
  linarith

theorem tendsto_alaeiQ : Tendsto alaeiQ atTop (𝓝 0) := by
  have hup : Tendsto (fun p : ℝ => 1 / (p ^ 2 - 1)) atTop (𝓝 0) := by
    have h : Tendsto (fun p : ℝ => p ^ 2 - 1) atTop atTop := by
      have := tendsto_atTop_add_const_right atTop (-1)
        (tendsto_pow_atTop (α := ℝ) (n := 2) two_ne_zero)
      simpa [sub_eq_add_neg] using this
    exact h.inv_tendsto_atTop.congr fun p => by simp [one_div]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_gt_atTop 1] with p hp using (alaeiQ_pos hp).le
  · filter_upwards [eventually_gt_atTop 1] with p hp using (alaeiQ_le hp).trans (log_ratio_le hp)

theorem tendsto_alaeiV : Tendsto alaeiV atTop (𝓝 0) := by
  have hup : Tendsto (fun p : ℝ => 2 / p) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_gt_atTop 1] with p hp using (alaeiV_pos hp).le
  · filter_upwards [eventually_ge_atTop 2] with p hp
    refine (alaeiV_le (by linarith)).trans ?_
    rw [div_le_div_iff₀ (sq_sub_one_pos (by linarith)) (by linarith)]
    nlinarith

end Q

/-! ### The threshold and `ρ` -/

/-- `Q` takes the value `1` somewhere in `(1, 2)`. -/
theorem exists_alaeiQ_eq_one : ∃ p, 1 < p ∧ p < 2 ∧ alaeiQ p = 1 := by
  set p₀ : ℝ := 1 + 1 / 1000
  have hp₀ : 1 < p₀ := by norm_num [p₀]
  -- `Q p₀ ≥ log(p₀²/(p₀² - 1)) / 2 ≥ 1`
  have hQ₀ : 1 ≤ alaeiQ p₀ := by
    refine le_trans ?_ (half_log_le_alaeiQ hp₀)
    rw [le_div_iff₀ two_pos, one_mul, le_log_iff_exp_le (by
      have := one_lt_ratio hp₀; linarith)]
    have h2 : exp 2 < 8 := by
      have := exp_one_lt_d9
      have h : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
      rw [h]; nlinarith [exp_pos 1]
    refine le_trans h2.le ?_
    norm_num [p₀]
  -- `Q 2 ≤ log (4/3) < 1`
  have hQ₂ : alaeiQ 2 ≤ 1 := by
    refine (alaeiQ_le one_lt_two).trans ?_
    rw [log_le_iff_le_exp (by norm_num)]
    have := exp_one_gt_d9
    norm_num at this ⊢
    linarith
  have hcont : ContinuousOn alaeiQ (Icc p₀ 2) :=
    continuousOn_alaeiQ.mono fun x hx => lt_of_lt_of_le hp₀ hx.1
  obtain ⟨c, hc, hQc⟩ := intermediate_value_Icc' (show p₀ ≤ 2 by norm_num [p₀]) hcont
    ⟨hQ₂, hQ₀⟩
  refine ⟨c, lt_of_lt_of_le hp₀ hc.1, lt_of_le_of_ne hc.2 ?_, hQc⟩
  rintro rfl
  have hstrict : alaeiQ 2 < 1 := by
    refine lt_of_le_of_lt (alaeiQ_le one_lt_two) ?_
    rw [log_lt_iff_lt_exp (by norm_num)]
    have := exp_one_gt_d9
    norm_num at this ⊢
    linarith
  linarith

/-- **The threshold `Q⁻¹(1)`.** -/
noncomputable def alaeiThreshold : ℝ := exists_alaeiQ_eq_one.choose

theorem one_lt_alaeiThreshold : 1 < alaeiThreshold := exists_alaeiQ_eq_one.choose_spec.1

theorem alaeiThreshold_lt_two : alaeiThreshold < 2 := exists_alaeiQ_eq_one.choose_spec.2.1

theorem alaeiQ_alaeiThreshold : alaeiQ alaeiThreshold = 1 := exists_alaeiQ_eq_one.choose_spec.2.2

/-- The threshold is the only solution of `Q p = 1` in `(1, ∞)`. -/
theorem eq_alaeiThreshold {p : ℝ} (hp : 1 < p) (hQ : alaeiQ p = 1) : p = alaeiThreshold :=
  strictAntiOn_alaeiQ.injOn hp one_lt_alaeiThreshold (hQ.trans alaeiQ_alaeiThreshold.symm)

/-- `Q p ≤ 1` exactly from the threshold on. -/
theorem alaeiQ_le_one_iff {p : ℝ} (hp : 1 < p) : alaeiQ p ≤ 1 ↔ alaeiThreshold ≤ p := by
  rw [← alaeiQ_alaeiThreshold]
  exact strictAntiOn_alaeiQ.le_iff_ge hp one_lt_alaeiThreshold

/-- **The constant `ρ = 1 + V(Q⁻¹(1))`** (Alaei et al. 2019, Theorem 1.1). -/
noncomputable def alaeiRho : ℝ := 1 + alaeiV alaeiThreshold

/-! ### `V` is onto `(0, ∞)` -/

/-- Every positive level is a value of `V` on `(1, ∞)`. -/
theorem exists_alaeiV_eq {S : ℝ} (hS : 0 < S) : ∃ p, 1 < p ∧ alaeiV p = S := by
  -- a point where `V ≥ S`
  set t : ℝ := exp (-S) / 3 with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 / 3 := by
    rw [ht, div_le_div_iff_of_pos_right (by norm_num)]
    exact exp_le_one_iff.2 (by linarith)
  set p₀ := 1 + t
  have hp₀ : 1 < p₀ := by simp only [p₀]; linarith
  have hV₀ : S ≤ alaeiV p₀ := by
    refine le_trans ?_ (log_ratio_le_alaeiV hp₀)
    rw [le_log_iff_exp_le (by linarith [one_lt_ratio hp₀])]
    have hd : 0 < p₀ ^ 2 - 1 := sq_sub_one_pos hp₀
    have hd3 : p₀ ^ 2 - 1 ≤ 3 * t := by simp only [p₀]; nlinarith
    rw [le_div_iff₀ hd]
    have : exp S * (3 * t) = 1 := by
      have e : exp S * (3 * t) = exp S * exp (-S) := by rw [ht]; ring
      rw [e, ← exp_add, add_neg_cancel, exp_zero]
    nlinarith [exp_pos S, mul_le_mul_of_nonneg_left hd3 (exp_pos S).le, one_lt_ratio hp₀]
  -- a point where `V ≤ S`
  set p₁ := max 2 (2 / S)
  have hp₁ : 1 < p₁ := lt_of_lt_of_le one_lt_two (le_max_left _ _)
  have hV₁ : alaeiV p₁ ≤ S := by
    have h2 : 2 ≤ p₁ := le_max_left _ _
    refine (alaeiV_le hp₁).trans ?_
    have hp1pos : 0 < p₁ := by linarith
    have : p₁ / (p₁ ^ 2 - 1) ≤ 2 / p₁ := by
      rw [div_le_div_iff₀ (sq_sub_one_pos hp₁) hp1pos]; nlinarith
    refine this.trans ?_
    rw [div_le_iff₀ hp1pos]
    have := le_max_right 2 (2 / S)
    rw [div_le_iff₀ hS] at this
    linarith
  have hle : p₀ ≤ p₁ := by
    have : p₀ ≤ 2 := by simp only [p₀]; linarith
    exact this.trans (le_max_left _ _)
  obtain ⟨c, hc, hVc⟩ := intermediate_value_Icc' hle
    (continuousOn_alaeiV.mono fun x hx => lt_of_lt_of_le hp₀ hx.1) ⟨hV₁, hV₀⟩
  exact ⟨c, lt_of_lt_of_le hp₀ hc.1, hVc⟩

end MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation
