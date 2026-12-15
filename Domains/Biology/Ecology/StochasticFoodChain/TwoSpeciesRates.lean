/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib

/-!
# Long-run rates for a prey/predator pair: a deterministic, pathwise helper

Parameters `s > 0`, `c` (any sign), `α > 0`, `e > 0`, `d > 0`.
Continuous, everywhere positive paths `y₀ y₁ : ℝ≥0 → ℝ` satisfy, for every `t : ℝ≥0`,

* `log (y₀ t) = log (y₀ 0) + (∫₀ᵗ (c - s y₀ - α y₁)) + w₀ t`,
* `log (y₁ t) = log (y₁ 0) + (∫₀ᵗ (-d + e y₀)) + w₁ t`,

where the continuous noise paths `w₀ w₁` have the growth property `GrowthProp`
(for every `ε > 0`, eventually `|w u| ≤ ε t` for all `u ≤ t`).

The key step is the exact identity (`Hyp.exp_identity`)
`exp (s ∫₀ᵗ y₀) = 1 + s y₀(0) ∫₀ᵗ exp (c u + w₀ u - α ∫₀ᵘ y₁) du`,
which follows from the fundamental theorem of calculus, and gives two-sided bounds on
`∫₀ᵗ y₀` without any comparison argument.
-/

@[expose] public section


open Filter Topology MeasureTheory intervalIntegral Set
open scoped NNReal

namespace Domains.Biology.Ecology.StochasticFoodChain.TwoSpeciesRates
/- The growth property `G w` of a noise path. -/
def GrowthProp (w : ℝ≥0 → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ≥0 in atTop, ∀ u : ℝ≥0, u ≤ t → |w u| ≤ ε * t

/- Time average `avg y t = t⁻¹ ∫₀ᵗ y`. -/
noncomputable def avg (y : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  (t : ℝ)⁻¹ * ∫ u in (0:ℝ)..(t:ℝ), y u.toNNReal

/- Logarithmic growth rate `rate y t = t⁻¹ log (y t)`. -/
noncomputable def rate (y : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  (t : ℝ)⁻¹ * Real.log (y t)

/- Primitive `F y t = ∫₀ᵗ y` as a function of a real upper limit. -/
noncomputable def F (y : ℝ≥0 → ℝ) (t : ℝ) : ℝ :=
  ∫ u in (0:ℝ)..t, y u.toNNReal

lemma avg_eq (y : ℝ≥0 → ℝ) (t : ℝ≥0) : avg y t = (t : ℝ)⁻¹ * F y t := rfl

/-! ### Generic lemmas about eventual linear bounds -/

lemma eventually_le_mul (K η : ℝ) (hη : 0 < η) : ∀ᶠ t : ℝ≥0 in atTop, K ≤ η * t := by
  filter_upwards [eventually_ge_atTop (K / η).toNNReal] with t ht
  have h1 := Real.toNNReal_le_iff_le_coe.mp ht
  rw [div_le_iff₀ hη] at h1
  linarith

lemma tendsto_of_bounds {f : ℝ≥0 → ℝ} {L : ℝ}
    (h : ∀ η > 0, ∀ᶠ t : ℝ≥0 in atTop, (L - η) * t ≤ f t ∧ f t ≤ (L + η) * t) :
    Tendsto (fun t : ℝ≥0 => (t:ℝ)⁻¹ * f t) atTop (𝓝 L) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h (ε/2) (by positivity), eventually_gt_atTop 0] with t ht ht0
  have ht0' : (0:ℝ) < t := ht0
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor
  · have h1 : (t:ℝ)⁻¹ * f t ≤ L + ε/2 := by
      rw [inv_mul_le_iff₀ ht0']; linarith [ht.2]
    linarith
  · have h1 : L - ε/2 ≤ (t:ℝ)⁻¹ * f t := by
      rw [le_inv_mul_iff₀ ht0']; linarith [ht.1]
    linarith

lemma eventually_le_of_tendsto_zero {f : ℝ≥0 → ℝ}
    (h : Tendsto (fun t : ℝ≥0 => (t:ℝ)⁻¹ * f t) atTop (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ t : ℝ≥0 in atTop, f t ≤ ε * t := by
  intro ε hε
  filter_upwards [h.eventually (gt_mem_nhds hε), eventually_gt_atTop 0] with t h1 h2
  have h3 : (0:ℝ) < t := h2
  rw [inv_mul_lt_iff₀ h3] at h1
  linarith

lemma eventually_log_le_of_tendsto {y : ℝ≥0 → ℝ} {L δ : ℝ} (hLδ : L < -δ)
    (h : Tendsto (rate y) atTop (𝓝 L)) :
    ∀ᶠ t : ℝ≥0 in atTop, Real.log (y t) ≤ -δ * t := by
  filter_upwards [h.eventually (gt_mem_nhds hLδ), eventually_gt_atTop 0] with t h1 h2
  have h3 : (0:ℝ) < t := h2
  simp only [rate] at h1
  rw [inv_mul_lt_iff₀ h3] at h1
  linarith

lemma tendsto_div_of_growth {w : ℝ≥0 → ℝ} (hw : GrowthProp w) :
    Tendsto (fun t : ℝ≥0 => (t:ℝ)⁻¹ * w t) atTop (𝓝 0) := by
  apply tendsto_of_bounds
  intro η hη
  filter_upwards [hw η hη] with t ht
  have h1 := abs_le.mp (ht t le_rfl)
  constructor <;> linarith [h1.1, h1.2]

lemma tendsto_const_div (K : ℝ) : Tendsto (fun t : ℝ≥0 => (t:ℝ)⁻¹ * K) atTop (𝓝 0) := by
  apply tendsto_of_bounds
  intro η hη
  filter_upwards [eventually_le_mul K η hη, eventually_le_mul (-K) η hη] with t h1 h2
  constructor <;> linarith

lemma F_nonneg {y : ℝ≥0 → ℝ} (hp : ∀ t, 0 < y t) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ F y t :=
  intervalIntegral.integral_nonneg ht (fun _ _ => (hp _).le)

lemma F_mono {y : ℝ≥0 → ℝ} (hc : Continuous y) (hp : ∀ t, 0 < y t) {u t : ℝ}
    (hut : u ≤ t) : F y u ≤ F y t := by
  have hfc : Continuous (fun v : ℝ => y v.toNNReal) := hc.comp continuous_real_toNNReal
  unfold F
  rw [← intervalIntegral.integral_add_adjacent_intervals (hfc.intervalIntegrable 0 u)
    (hfc.intervalIntegrable u t)]
  have h1 : 0 ≤ ∫ v in u..t, y v.toNNReal :=
    intervalIntegral.integral_nonneg hut (fun v _ => (hp _).le)
  linarith

lemma hasDerivAt_F {y : ℝ≥0 → ℝ} (hc : Continuous y) (x : ℝ) :
    HasDerivAt (F y) (y x.toNNReal) x :=
  ((hc.comp continuous_real_toNNReal).integral_hasStrictDerivAt 0 x).hasDerivAt

lemma continuous_F {y : ℝ≥0 → ℝ} (hc : Continuous y) : Continuous (F y) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_F hc x).continuousAt

lemma F_zero (y : ℝ≥0 → ℝ) : F y 0 = 0 := by simp [F]

/- A path whose logarithm eventually lies below `-δ t` has time average tending to `0`. -/
lemma tendsto_avg_zero_of_log_le {y : ℝ≥0 → ℝ} (hc : Continuous y) (hp : ∀ t, 0 < y t)
    {δ : ℝ} (hδ : 0 < δ) (h : ∀ᶠ t : ℝ≥0 in atTop, Real.log (y t) ≤ -δ * t) :
    Tendsto (avg y) atTop (𝓝 0) := by
  have hfc : Continuous (fun u : ℝ => y u.toNNReal) := hc.comp continuous_real_toNNReal
  apply tendsto_of_bounds
  intro η hη
  have hsmall : ∀ᶠ t : ℝ≥0 in atTop, y t ≤ η / 2 := by
    filter_upwards [h, eventually_le_mul (-Real.log (η/2)) δ hδ] with t h1 h2
    have h3 : Real.log (y t) ≤ Real.log (η / 2) := by linarith
    exact (Real.log_le_log_iff (hp t) (by positivity)).mp h3
  obtain ⟨T, hT⟩ := eventually_atTop.mp hsmall
  filter_upwards [eventually_ge_atTop T,
    eventually_le_mul (∫ u in (0:ℝ)..(T:ℝ), y u.toNNReal) (η/2) (by positivity)] with t htT hC
  have hTt : (T:ℝ) ≤ t := htT
  have hT0 : (0:ℝ) ≤ T := T.coe_nonneg
  have ht0 : (0:ℝ) ≤ t := t.coe_nonneg
  constructor
  · have h1 : 0 ≤ ∫ u in (0:ℝ)..(t:ℝ), y u.toNNReal :=
      intervalIntegral.integral_nonneg ht0 (fun u _ => (hp _).le)
    nlinarith
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hfc.intervalIntegrable 0 T)
      (hfc.intervalIntegrable T t)]
    have h2 : ∫ u in (T:ℝ)..(t:ℝ), y u.toNNReal ≤ ∫ u in (T:ℝ)..(t:ℝ), η / 2 := by
      apply intervalIntegral.integral_mono_on hTt (hfc.intervalIntegrable _ _)
        intervalIntegrable_const
      intro u hu
      apply hT
      exact (Real.le_toNNReal_iff_coe_le (hT0.trans hu.1)).mpr hu.1
    rw [intervalIntegral.integral_const, smul_eq_mul] at h2
    nlinarith [mul_nonneg hT0 hη.le]

lemma integral_exp_lin (c k : ℝ) (hc : c ≠ 0) (t : ℝ) :
    ∫ u in (0:ℝ)..t, Real.exp (c * u - k) = (Real.exp (c * t - k) - Real.exp (-k)) / c := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u => Real.exp (c * u - k) / c) (f' := fun u => Real.exp (c * u - k))
    (a := 0) (b := t) (fun x _ => ?_) ?_
  · rw [h]; simp only [mul_zero, zero_sub]; ring
  · have h1 : HasDerivAt (fun u => Real.exp (c * u - k)) (Real.exp (c * x - k) * c) x := by
      have h0 := ((hasDerivAt_id x).const_mul c).sub_const k
      simpa using h0.exp
    have h2 := h1.div_const c
    convert h2 using 1
    field_simp
  · exact (by fun_prop : Continuous fun u => Real.exp (c * u - k)).intervalIntegrable _ _

/-! ### The model hypotheses -/

/- The standing hypotheses of the two-species model. -/
structure Hyp (s c α e d : ℝ) (y₀ y₁ w₀ w₁ : ℝ≥0 → ℝ) : Prop where
  hs : 0 < s
  hα : 0 < α
  he : 0 < e
  hd : 0 < d
  cy₀ : Continuous y₀
  cy₁ : Continuous y₁
  py₀ : ∀ t, 0 < y₀ t
  py₁ : ∀ t, 0 < y₁ t
  cw₀ : Continuous w₀
  G₀ : GrowthProp w₀
  G₁ : GrowthProp w₁
  eq₀ : ∀ t : ℝ≥0, Real.log (y₀ t) = Real.log (y₀ 0) +
    (∫ u in (0:ℝ)..(t:ℝ), (c - s * y₀ u.toNNReal - α * y₁ u.toNNReal)) + w₀ t
  eq₁ : ∀ t : ℝ≥0, Real.log (y₁ t) = Real.log (y₁ 0) +
    (∫ u in (0:ℝ)..(t:ℝ), (-d + e * y₀ u.toNNReal)) + w₁ t

namespace Hyp

variable {s c α e d : ℝ} {y₀ y₁ w₀ w₁ : ℝ≥0 → ℝ} (H : Hyp s c α e d y₀ y₁ w₀ w₁)
include H

lemma eq₀' (t : ℝ≥0) :
    Real.log (y₀ t) = Real.log (y₀ 0) + (c * t - s * F y₀ t - α * F y₁ t) + w₀ t := by
  have hf := H.cy₀
  have hg := H.cy₁
  rw [H.eq₀ t, intervalIntegral.integral_sub, intervalIntegral.integral_sub,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  · simp only [F, smul_eq_mul, sub_zero]; ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

lemma eq₁' (t : ℝ≥0) :
    Real.log (y₁ t) = Real.log (y₁ 0) + (-d * t + e * F y₀ t) + w₁ t := by
  have hf := H.cy₀
  rw [H.eq₁ t, intervalIntegral.integral_add, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul]
  · simp only [F, smul_eq_mul, sub_zero]; ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

/- The exact identity `exp (s ∫₀ᵗ y₀) = 1 + s y₀(0) ∫₀ᵗ exp (c u + w₀ u - α ∫₀ᵘ y₁) du`. -/
lemma exp_identity (t : ℝ≥0) :
    Real.exp (s * F y₀ t) =
      1 + s * y₀ 0 * ∫ u in (0:ℝ)..(t:ℝ), Real.exp (c * u + w₀ u.toNNReal - α * F y₁ u) := by
  have hBc := continuous_F H.cy₁
  have hw := H.cw₀
  have hint : Continuous
      (fun u : ℝ => s * y₀ 0 * Real.exp (c * u + w₀ u.toNNReal - α * F y₁ u)) := by
    fun_prop
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => Real.exp (s * F y₀ x))
    (f' := fun u => s * y₀ 0 * Real.exp (c * u + w₀ u.toNNReal - α * F y₁ u))
    (a := 0) (b := t) ?_ (hint.intervalIntegrable _ _)
  · rw [intervalIntegral.integral_const_mul] at key
    simp only [F_zero, mul_zero, Real.exp_zero] at key
    linarith
  · intro x hx
    have hx0 : 0 ≤ x := by
      rw [Set.uIcc_of_le t.coe_nonneg] at hx
      exact hx.1
    have h1 := ((hasDerivAt_F H.cy₀ x).const_mul s).exp
    convert h1 using 1
    have e0 := H.eq₀' x.toNNReal
    rw [Real.coe_toNNReal x hx0] at e0
    rw [← Real.exp_log (H.py₀ x.toNNReal), e0]
    have h2 : Real.exp (s * F y₀ x) *
        Real.exp (Real.log (y₀ 0) + (c * x - s * F y₀ x - α * F y₁ x) + w₀ x.toNNReal) =
        y₀ 0 * Real.exp (c * x + w₀ x.toNNReal - α * F y₁ x) := by
      rw [← Real.exp_add,
        show s * F y₀ x + (Real.log (y₀ 0) + (c * x - s * F y₀ x - α * F y₁ x) + w₀ x.toNNReal)
          = Real.log (y₀ 0) + (c * x + w₀ x.toNNReal - α * F y₁ x) by ring,
        Real.exp_add, Real.exp_log (H.py₀ 0)]
    linear_combination (-s) * h2

/- Upper bound: `limsup t⁻¹ ∫₀ᵗ y₀ ≤ max c 0 / s`. -/
lemma upper : ∀ η > 0, ∀ᶠ t : ℝ≥0 in atTop, F y₀ t ≤ (max c 0 / s + η) * t := by
  intro η hη
  have hs := H.hs
  obtain ⟨ε, hε0, hεη⟩ : ∃ ε : ℝ, 0 < ε ∧ 3 * ε = s * η :=
    ⟨s * η / 3, by positivity, by ring⟩
  have hK : 0 ≤ s * y₀ 0 := (mul_pos hs (H.py₀ 0)).le
  filter_upwards [H.G₀ ε hε0, eventually_le_mul (Real.log (1 + s * y₀ 0 / ε)) ε hε0]
    with t hw hlog
  have ht0 : (0:ℝ) ≤ t := t.coe_nonneg
  have hm : 0 ≤ max c 0 := le_max_right _ _
  have hBc := continuous_F H.cy₁
  have hwc := H.cw₀
  have hcont : Continuous (fun u : ℝ => Real.exp (c * u + w₀ u.toNNReal - α * F y₁ u)) := by
    fun_prop
  have hI : ∫ u in (0:ℝ)..(t:ℝ), Real.exp (c * u + w₀ u.toNNReal - α * F y₁ u) ≤
      t * Real.exp ((max c 0 + ε) * t) := by
    have h1 : (∫ u in (0:ℝ)..(t:ℝ), Real.exp (c * u + w₀ u.toNNReal - α * F y₁ u)) ≤
        ∫ _u in (0:ℝ)..(t:ℝ), Real.exp ((max c 0 + ε) * t) := by
      apply intervalIntegral.integral_mono_on ht0 (hcont.intervalIntegrable _ _)
        intervalIntegrable_const
      intro u hu
      apply Real.exp_le_exp.mpr
      have hu0 : 0 ≤ u := hu.1
      have hW := (abs_le.mp (hw _ (Real.toNNReal_le_iff_le_coe.mpr hu.2))).2
      have hB : 0 ≤ F y₁ u := F_nonneg H.py₁ hu0
      have hcu : c * u ≤ max c 0 * t :=
        calc c * u ≤ max c 0 * u := mul_le_mul_of_nonneg_right (le_max_left _ _) hu0
          _ ≤ max c 0 * t := mul_le_mul_of_nonneg_left hu.2 hm
      nlinarith [mul_nonneg H.hα.le hB]
    simpa [intervalIntegral.integral_const] using h1
  have h1 : (t:ℝ) ≤ Real.exp (ε * t) / ε := by
    rw [le_div_iff₀ hε0]; nlinarith [Real.add_one_le_exp (ε * t)]
  have h2 : 1 ≤ Real.exp ((max c 0 + 2 * ε) * t) := Real.one_le_exp (by positivity)
  have h3 : Real.exp (s * F y₀ t) ≤
      Real.exp (Real.log (1 + s * y₀ 0 / ε) + (max c 0 + 2 * ε) * t) := by
    rw [Real.exp_add, Real.exp_log (by positivity), H.exp_identity t]
    calc 1 + s * y₀ 0 * ∫ u in (0:ℝ)..(t:ℝ), Real.exp (c * u + w₀ u.toNNReal - α * F y₁ u)
        ≤ 1 + s * y₀ 0 * (t * Real.exp ((max c 0 + ε) * t)) := by gcongr
      _ ≤ 1 + s * y₀ 0 * (Real.exp (ε * t) / ε * Real.exp ((max c 0 + ε) * t)) := by gcongr
      _ = 1 + s * y₀ 0 / ε * Real.exp ((max c 0 + 2 * ε) * t) := by
          rw [show (max c 0 + 2 * ε) * t = ε * t + (max c 0 + ε) * t by ring, Real.exp_add]
          ring
      _ ≤ (1 + s * y₀ 0 / ε) * Real.exp ((max c 0 + 2 * ε) * t) := by
          have : 0 ≤ s * y₀ 0 / ε := by positivity
          nlinarith
  have h4 := Real.exp_le_exp.mp h3
  rw [← mul_le_mul_iff_of_pos_left hs]
  have h5 : s * ((max c 0 / s + η) * t) = (max c 0 + 3 * ε) * t := by
    rw [hεη]; field_simp
  rw [h5]
  nlinarith

/- Lower bound (prey viable): if `∫₀ᵗ y₁ = o(t)` then `liminf t⁻¹ ∫₀ᵗ y₀ ≥ c / s`. -/
lemma lower (hc : 0 < c) (hB : ∀ ε > 0, ∀ᶠ t : ℝ≥0 in atTop, F y₁ t ≤ ε * t) :
    ∀ η > 0, ∀ᶠ t : ℝ≥0 in atTop, (c / s - η) * t ≤ F y₀ t := by
  intro η hη
  have hs := H.hs
  have hα := H.hα
  obtain ⟨ε, hε0, hεη⟩ : ∃ ε : ℝ, 0 < ε ∧ (2 + α) * ε = s * η :=
    ⟨s * η / (2 + α), by positivity, by field_simp⟩
  have hy0 := H.py₀ 0
  have hKpos : 0 < s * y₀ 0 / (2 * c) := by positivity
  filter_upwards [H.G₀ ε hε0, hB ε hε0,
    eventually_le_mul (-Real.log (s * y₀ 0 / (2 * c))) ε hε0,
    eventually_le_mul (Real.log 2) c hc] with t hw hBt hlogK hlog2
  have ht0 : (0:ℝ) ≤ t := t.coe_nonneg
  have hBc := continuous_F H.cy₁
  have hwc := H.cw₀
  have hcont : Continuous (fun u : ℝ => Real.exp (c * u + w₀ u.toNNReal - α * F y₁ u)) := by
    fun_prop
  have hI : (Real.exp (c * t - (1 + α) * ε * t) - Real.exp (-((1 + α) * ε * t))) / c ≤
      ∫ u in (0:ℝ)..(t:ℝ), Real.exp (c * u + w₀ u.toNNReal - α * F y₁ u) := by
    rw [← integral_exp_lin c ((1 + α) * ε * t) hc.ne' t]
    apply intervalIntegral.integral_mono_on ht0
      (Continuous.intervalIntegrable
        (by fun_prop : Continuous fun u : ℝ => Real.exp (c * u - (1 + α) * ε * t)) _ _)
      (hcont.intervalIntegrable _ _)
    intro u hu
    apply Real.exp_le_exp.mpr
    have hW := (abs_le.mp (hw _ (Real.toNNReal_le_iff_le_coe.mpr hu.2))).1
    have hBu : F y₁ u ≤ F y₁ t := F_mono H.cy₁ H.py₁ hu.2
    nlinarith [mul_le_mul_of_nonneg_left (hBu.trans hBt) hα.le]
  have h2 : 2 ≤ Real.exp (c * t) := by
    calc (2:ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (c * t) := Real.exp_le_exp.mpr hlog2
  have h3 : Real.exp (Real.log (s * y₀ 0 / (2 * c)) + (c * t - (1 + α) * ε * t)) ≤
      Real.exp (s * F y₀ t) := by
    rw [Real.exp_add, Real.exp_log hKpos, H.exp_identity t]
    have hsy : 0 < s * y₀ 0 := by positivity
    have hk := Real.exp_pos (-((1 + α) * ε * t))
    have hsplit : Real.exp (c * t - (1 + α) * ε * t) =
        Real.exp (c * t) * Real.exp (-((1 + α) * ε * t)) := by
      rw [← Real.exp_add]; ring_nf
    have hIpos : 0 ≤ ∫ u in (0:ℝ)..(t:ℝ), Real.exp (c * u + w₀ u.toNNReal - α * F y₁ u) :=
      intervalIntegral.integral_nonneg ht0 (fun u _ => (Real.exp_pos _).le)
    calc s * y₀ 0 / (2 * c) * Real.exp (c * t - (1 + α) * ε * t)
        = s * y₀ 0 * ((Real.exp (c * t - (1 + α) * ε * t)
            - Real.exp (c * t - (1 + α) * ε * t) / 2) / c) := by
          field_simp; ring
      _ ≤ s * y₀ 0 *
            ((Real.exp (c * t - (1 + α) * ε * t) - Real.exp (-((1 + α) * ε * t))) / c) := by
          gcongr
          rw [hsplit]
          nlinarith
      _ ≤ s * y₀ 0 * ∫ u in (0:ℝ)..(t:ℝ), Real.exp (c * u + w₀ u.toNNReal - α * F y₁ u) := by
          gcongr
      _ ≤ 1 + s * y₀ 0 * ∫ u in (0:ℝ)..(t:ℝ), Real.exp (c * u + w₀ u.toNNReal - α * F y₁ u) := by
          linarith
  have h4 := Real.exp_le_exp.mp h3
  rw [← mul_le_mul_iff_of_pos_left hs]
  have h5 : s * ((c / s - η) * t) = (c - (2 + α) * ε) * t := by
    rw [hεη]; field_simp
  rw [h5]
  nlinarith

end Hyp

/-! ### Main theorems -/

/- **Prey not viable** (`c ≤ 0`): `rate y₀ → c`, `rate y₁ → -d`, `avg y₀ → 0`, `avg y₁ → 0`. -/
theorem prey_not_viable {s c α e d : ℝ} (hs : 0 < s) (hα : 0 < α) (he : 0 < e) (hd : 0 < d)
    {y₀ y₁ w₀ w₁ : ℝ≥0 → ℝ}
    (hy₀c : Continuous y₀) (hy₁c : Continuous y₁) (hy₀p : ∀ t, 0 < y₀ t) (hy₁p : ∀ t, 0 < y₁ t)
    (hw₀c : Continuous w₀) (hG₀ : GrowthProp w₀) (hG₁ : GrowthProp w₁)
    (h₀ : ∀ t : ℝ≥0, Real.log (y₀ t) = Real.log (y₀ 0) +
      (∫ u in (0:ℝ)..(t:ℝ), (c - s * y₀ u.toNNReal - α * y₁ u.toNNReal)) + w₀ t)
    (h₁ : ∀ t : ℝ≥0, Real.log (y₁ t) = Real.log (y₁ 0) +
      (∫ u in (0:ℝ)..(t:ℝ), (-d + e * y₀ u.toNNReal)) + w₁ t)
    (hc : c ≤ 0) :
    Tendsto (rate y₀) atTop (𝓝 c) ∧ Tendsto (rate y₁) atTop (𝓝 (-d)) ∧
      Tendsto (avg y₀) atTop (𝓝 0) ∧ Tendsto (avg y₁) atTop (𝓝 0) := by
  have H : Hyp s c α e d y₀ y₁ w₀ w₁ :=
    ⟨hs, hα, he, hd, hy₀c, hy₁c, hy₀p, hy₁p, hw₀c, hG₀, hG₁, h₀, h₁⟩
  -- avg y₀ → 0
  have hA : Tendsto (avg y₀) atTop (𝓝 0) := by
    change Tendsto (fun t : ℝ≥0 => (t:ℝ)⁻¹ * F y₀ t) atTop (𝓝 0)
    apply tendsto_of_bounds
    intro η hη
    filter_upwards [H.upper η hη] with t ht
    rw [max_eq_right hc, zero_div, zero_add] at ht
    have h1 := F_nonneg hy₀p t.coe_nonneg
    have h2 : (0:ℝ) ≤ t := t.coe_nonneg
    constructor <;> nlinarith
  -- rate y₁ → -d
  have hR1 : Tendsto (rate y₁) atTop (𝓝 (-d)) := by
    have h := (((tendsto_const_div (Real.log (y₁ 0))).add
      (tendsto_const_nhds (x := -d))).add (hA.const_mul e)).add (tendsto_div_of_growth hG₁)
    rw [show (0:ℝ) + -d + e * 0 + 0 = -d by ring] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have ht' : (t:ℝ) ≠ 0 := (NNReal.coe_pos.mpr ht).ne'
    simp only [rate, avg_eq]
    rw [H.eq₁' t]
    field_simp
    ring
  -- avg y₁ → 0
  have hB1 : Tendsto (avg y₁) atTop (𝓝 0) :=
    tendsto_avg_zero_of_log_le hy₁c hy₁p (half_pos hd)
      (eventually_log_le_of_tendsto (by linarith) hR1)
  -- rate y₀ → c
  have hR0 : Tendsto (rate y₀) atTop (𝓝 c) := by
    have h := ((((tendsto_const_div (Real.log (y₀ 0))).add
      (tendsto_const_nhds (x := c))).sub (hA.const_mul s)).sub (hB1.const_mul α)).add
      (tendsto_div_of_growth hG₀)
    rw [show (0:ℝ) + c - s * 0 - α * 0 + 0 = c by ring] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have ht' : (t:ℝ) ≠ 0 := (NNReal.coe_pos.mpr ht).ne'
    simp only [rate, avg_eq]
    rw [H.eq₀' t]
    field_simp
    ring
  exact ⟨hR0, hR1, hA, hB1⟩

/- **Prey viable, predator not invading** (`0 < c`, `-d + e (c / s) < 0`):
`rate y₁ → -d + e (c / s)`, `avg y₀ → c / s`, `avg y₁ → 0`, `rate y₀ → 0`. -/
theorem prey_viable_predator_not_invading {s c α e d : ℝ} (hs : 0 < s) (hα : 0 < α) (he : 0 < e)
    (hd : 0 < d) {y₀ y₁ w₀ w₁ : ℝ≥0 → ℝ}
    (hy₀c : Continuous y₀) (hy₁c : Continuous y₁) (hy₀p : ∀ t, 0 < y₀ t) (hy₁p : ∀ t, 0 < y₁ t)
    (hw₀c : Continuous w₀) (hG₀ : GrowthProp w₀) (hG₁ : GrowthProp w₁)
    (h₀ : ∀ t : ℝ≥0, Real.log (y₀ t) = Real.log (y₀ 0) +
      (∫ u in (0:ℝ)..(t:ℝ), (c - s * y₀ u.toNNReal - α * y₁ u.toNNReal)) + w₀ t)
    (h₁ : ∀ t : ℝ≥0, Real.log (y₁ t) = Real.log (y₁ 0) +
      (∫ u in (0:ℝ)..(t:ℝ), (-d + e * y₀ u.toNNReal)) + w₁ t)
    (hc : 0 < c) (hinv : -d + e * (c / s) < 0) :
    Tendsto (rate y₁) atTop (𝓝 (-d + e * (c / s))) ∧ Tendsto (avg y₀) atTop (𝓝 (c / s)) ∧
      Tendsto (avg y₁) atTop (𝓝 0) ∧ Tendsto (rate y₀) atTop (𝓝 0) := by
  have H : Hyp s c α e d y₀ y₁ w₀ w₁ :=
    ⟨hs, hα, he, hd, hy₀c, hy₁c, hy₀p, hy₁p, hw₀c, hG₀, hG₁, h₀, h₁⟩
  -- Step 1: exponential decay of the predator
  obtain ⟨κ, hκ0, hκdef⟩ : ∃ κ : ℝ, 0 < κ ∧ κ = d - e * (c / s) := ⟨_, by linarith, rfl⟩
  have hdec : ∀ᶠ t : ℝ≥0 in atTop, Real.log (y₁ t) ≤ -(κ / 4) * t := by
    filter_upwards [H.upper (κ / (4 * e)) (by positivity),
      eventually_le_mul (Real.log (y₁ 0)) (κ / 4) (by positivity),
      hG₁ (κ / 4) (by positivity)] with t hA hl hw
    rw [H.eq₁' t]
    have hw' := (abs_le.mp (hw t le_rfl)).2
    rw [max_eq_left hc.le] at hA
    have h1 : e * F y₀ t ≤ (e * (c / s) + κ / 4) * t :=
      calc e * F y₀ t ≤ e * ((c / s + κ / (4 * e)) * t) := mul_le_mul_of_nonneg_left hA he.le
        _ = (e * (c / s) + κ / 4) * t := by field_simp
    nlinarith
  -- Step 2: avg y₁ → 0
  have hB1 : Tendsto (avg y₁) atTop (𝓝 0) :=
    tendsto_avg_zero_of_log_le hy₁c hy₁p (by positivity) hdec
  -- Step 3: avg y₀ → c / s
  have hA : Tendsto (avg y₀) atTop (𝓝 (c / s)) := by
    change Tendsto (fun t : ℝ≥0 => (t:ℝ)⁻¹ * F y₀ t) atTop (𝓝 (c / s))
    apply tendsto_of_bounds
    intro η hη
    filter_upwards [H.upper η hη, H.lower hc (eventually_le_of_tendsto_zero hB1) η hη]
      with t hup hlo
    rw [max_eq_left hc.le] at hup
    exact ⟨hlo, hup⟩
  -- Step 4: rate y₁ → -d + e c / s
  have hR1 : Tendsto (rate y₁) atTop (𝓝 (-d + e * (c / s))) := by
    have h := (((tendsto_const_div (Real.log (y₁ 0))).add
      (tendsto_const_nhds (x := -d))).add (hA.const_mul e)).add (tendsto_div_of_growth hG₁)
    rw [show (0:ℝ) + -d + e * (c / s) + 0 = -d + e * (c / s) by ring] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have ht' : (t:ℝ) ≠ 0 := (NNReal.coe_pos.mpr ht).ne'
    simp only [rate, avg_eq]
    rw [H.eq₁' t]
    field_simp
    ring
  -- Step 5: rate y₀ → 0
  have hR0 : Tendsto (rate y₀) atTop (𝓝 0) := by
    have h := ((((tendsto_const_div (Real.log (y₀ 0))).add
      (tendsto_const_nhds (x := c))).sub (hA.const_mul s)).sub (hB1.const_mul α)).add
      (tendsto_div_of_growth hG₀)
    rw [show (0:ℝ) + c - s * (c / s) - α * 0 + 0 = 0 by field_simp; ring] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have ht' : (t:ℝ) ≠ 0 := (NNReal.coe_pos.mpr ht).ne'
    simp only [rate, avg_eq]
    rw [H.eq₀' t]
    field_simp
    ring
  exact ⟨hR1, hA, hB1, hR0⟩

end Domains.Biology.Ecology.StochasticFoodChain.TwoSpeciesRates
end
