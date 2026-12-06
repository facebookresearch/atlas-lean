/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Concave curves on `(0, 1]` are integrals of their right derivatives

Let `g` be concave on `(0, 1]`. On `(0, 1)` it has the right derivative
`rightSlope g x = derivWithin g (Ioi x) x`, which is antitone there, and
`∫_a^b rightSlope g = g b - g a` for `0 < a ≤ b < 1`. If `g` is also nonnegative on `(0, 1]`,
then `rightSlope g` is integrable on `(0, 1]`, the number
`limitAtZero g = g (1 / 2) - ∫_0^{1/2} rightSlope g` is the limit of `g` at `0+`
(`tendsto_limitAtZero`), and `g s = limitAtZero g + ∫_0^s rightSlope g` for `s ∈ (0, 1)`. At
`s = 1`, where a concave function may drop, only `g 1 ≤ limitAtZero g + ∫_0^1 rightSlope g` holds,
and it can be strict.

`limitAtZero g` is defined for every `g`, but without these hypotheses it need not be the limit of
`g` at `0+`: a curve equal to `1` on `(0, 1/4)` and to `0` from `1/4` on has right derivative `0`
on `(0, 1)`, so its `limitAtZero` is `0` while the curve tends to `1`.
-/

@[expose] public section

open Set MeasureTheory Filter Topology
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw (rightSlope)

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

section ConcaveFTC

variable {g : ℝ → ℝ}

/-- The number `g (1 / 2) - ∫_0^{1/2} rightSlope g`, defined for every `g`. For `g` concave and
nonnegative on `(0, 1]` it is the limit of `g` at `0+` (`tendsto_limitAtZero`); for other `g` it
need not be. -/
noncomputable def limitAtZero (g : ℝ → ℝ) : ℝ :=
  g (1 / 2) - ∫ q in (0 : ℝ)..(1 / 2), rightSlope g q

theorem hasDerivWithinAt_rightSlope (hg : ConcaveOn ℝ (Ioc (0 : ℝ) 1) g) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) : HasDerivWithinAt g (rightSlope g x) (Ioi x) x := by
  have h := hg.neg.hasDerivWithinAt_rightDeriv_of_mem_interior
    (by rw [interior_Ioc]; exact hx)
  have hd : DifferentiableWithinAt ℝ g (Ioi x) x := by
    simpa using h.differentiableWithinAt.neg
  exact hd.hasDerivWithinAt

theorem antitoneOn_rightSlope_Ioo (hg : ConcaveOn ℝ (Ioc (0 : ℝ) 1) g) :
    AntitoneOn (rightSlope g) (Ioo 0 1) := by
  have h := hg.neg.monotoneOn_rightDeriv
  rw [interior_Ioc] at h
  intro x hx y hy hxy
  have := h hx hy hxy
  simp only [derivWithin.neg] at this
  unfold rightSlope
  linarith

private theorem continuousOn_Ioo_of_concave (hg : ConcaveOn ℝ (Ioc (0 : ℝ) 1) g) :
    ContinuousOn g (Ioo 0 1) := by
  have := hg.continuousOn_interior
  rwa [interior_Ioc] at this

/-- **Fundamental theorem of calculus inside `(0, 1)`.** For `g` concave on `(0, 1]` and
`0 < a ≤ b < 1`, `∫_a^b rightSlope g = g b - g a`. -/
theorem integral_rightSlope_eq (hg : ConcaveOn ℝ (Ioc (0 : ℝ) 1) g) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (hb : b < 1) : ∫ q in a..b, rightSlope g q = g b - g a := by
  have hsub : Icc a b ⊆ Ioo 0 1 := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
    ((continuousOn_Ioo_of_concave hg).mono hsub)
    (fun x hx => hasDerivWithinAt_rightSlope hg (hsub (Ioo_subset_Icc_self hx))) ?_
  refine AntitoneOn.intervalIntegrable ?_
  rw [uIcc_of_le hab]
  exact (antitoneOn_rightSlope_Ioo hg).mono hsub

theorem intervalIntegrable_rightSlope (hg : ConcaveOn ℝ (Ioc (0 : ℝ) 1) g) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) : IntervalIntegrable (rightSlope g) volume a b := by
  refine AntitoneOn.intervalIntegrable ?_
  rw [uIcc_of_le hab]
  exact (antitoneOn_rightSlope_Ioo hg).mono fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- For `g` concave and nonnegative on `(0, 1]` and `0 < a ≤ 1/2 ≤ b < 1`,
`∫_a^b |rightSlope g| ≤ 2 g (1/2) + 2 |rightSlope g (1/2)|`, a bound that does not depend on `a`
or `b`: the slope is at least its value at `1/2` to the left of `1/2` and at most that value to
the right. -/
theorem integral_abs_rightSlope_le (hg : ConcaveOn ℝ (Ioc (0 : ℝ) 1) g)
    (hnn : ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ g x) {a b : ℝ} (ha : 0 < a) (ha2 : a ≤ 1 / 2)
    (hb2 : 1 / 2 ≤ b) (hb : b < 1) :
    ∫ q in a..b, |rightSlope g q| ≤ 2 * g (1 / 2) + 2 * |rightSlope g (1 / 2)| := by
  set m := rightSlope g (1 / 2) with hm
  have hhalf : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hanti := antitoneOn_rightSlope_Ioo hg
  have hiL := intervalIntegrable_rightSlope hg ha ha2 (by norm_num)
  have hiR := intervalIntegrable_rightSlope hg (by norm_num) hb2 hb
  have hL : ∫ q in a..(1 / 2), |rightSlope g q| ≤ g (1 / 2) - g a + |m| := by
    have hle : ∀ q ∈ Icc a (1 / 2), |rightSlope g q| ≤ rightSlope g q + 2 * |m| := by
      intro q hq
      have hmq : m ≤ rightSlope g q :=
        hanti ⟨by linarith [hq.1], by linarith [hq.2]⟩ hhalf hq.2
      rcases le_or_gt 0 (rightSlope g q) with h | h
      · rw [abs_of_nonneg h]; linarith [abs_nonneg m]
      · rw [abs_of_neg h]
        have : m < 0 := lt_of_le_of_lt hmq h
        rw [abs_of_neg this]; linarith
    calc ∫ q in a..(1 / 2), |rightSlope g q|
        ≤ ∫ q in a..(1 / 2), (rightSlope g q + 2 * |m|) :=
          intervalIntegral.integral_mono_on ha2 hiL.abs (hiL.add intervalIntegrable_const) hle
      _ = (g (1 / 2) - g a) + 2 * |m| * (1 / 2 - a) := by
          rw [intervalIntegral.integral_add hiL intervalIntegrable_const,
            integral_rightSlope_eq hg ha ha2 (by norm_num), intervalIntegral.integral_const,
            smul_eq_mul]
          ring
      _ ≤ g (1 / 2) - g a + |m| := by nlinarith [abs_nonneg m]
  have hR : ∫ q in (1 / 2)..b, |rightSlope g q| ≤ g (1 / 2) - g b + |m| := by
    have hle : ∀ q ∈ Icc (1 / 2) b, |rightSlope g q| ≤ -rightSlope g q + 2 * |m| := by
      intro q hq
      have hmq : rightSlope g q ≤ m :=
        hanti hhalf ⟨by linarith [hq.1], by linarith [hq.2]⟩ hq.1
      rcases le_or_gt 0 (rightSlope g q) with h | h
      · rw [abs_of_nonneg h]
        have : 0 ≤ m := le_trans h hmq
        rw [abs_of_nonneg this]; linarith
      · rw [abs_of_neg h]; linarith [abs_nonneg m]
    calc ∫ q in (1 / 2)..b, |rightSlope g q|
        ≤ ∫ q in (1 / 2)..b, (-rightSlope g q + 2 * |m|) :=
          intervalIntegral.integral_mono_on hb2 hiR.abs (hiR.neg.add intervalIntegrable_const)
            hle
      _ = -(g b - g (1 / 2)) + 2 * |m| * (b - 1 / 2) := by
          rw [intervalIntegral.integral_add (f := fun q => -rightSlope g q) (g := fun _ => 2 * |m|)
            hiR.neg intervalIntegrable_const,
            intervalIntegral.integral_neg, integral_rightSlope_eq hg (by norm_num) hb2 hb,
            intervalIntegral.integral_const, smul_eq_mul]
          ring
      _ ≤ g (1 / 2) - g b + |m| := by nlinarith [abs_nonneg m]
  rw [← intervalIntegral.integral_add_adjacent_intervals hiL.abs hiR.abs]
  have hga := hnn a ⟨ha, by linarith⟩
  have hgb := hnn b ⟨by linarith, hb.le⟩
  linarith

/-- For `g` concave and nonnegative on `(0, 1]`, `rightSlope g` is integrable on `(0, 1]`. -/
theorem integrableOn_rightSlope (hg : ConcaveOn ℝ (Ioc (0 : ℝ) 1) g)
    (hnn : ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ g x) : IntegrableOn (rightSlope g) (Ioc 0 1) := by
  set a : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 3)
  set b : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 3)
  have ha0 : ∀ n, 0 < a n := fun n => by positivity
  have ha2 : ∀ n, a n ≤ 1 / 2 := fun n => by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    simp only [a]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hb2 : ∀ n, 1 / 2 ≤ b n := fun n => by have := ha2 n; simp only [b]; linarith
  have hb1 : ∀ n, b n < 1 := fun n => by have := ha0 n; simp only [b]; linarith
  have hta : Tendsto a atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 2)
    refine this.congr fun n => ?_
    simp only [Function.comp, a, Nat.cast_add, Nat.cast_ofNat]
    ring_nf
  have htb : Tendsto b atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub hta
    rw [sub_zero] at this
    exact this
  refine integrableOn_Ioc_of_intervalIntegral_norm_bounded
    (I := 2 * g (1 / 2) + 2 * |rightSlope g (1 / 2)|) (l := atTop) (fun n => ?_) hta htb
    (Eventually.of_forall fun n => ?_)
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ((ha2 n).trans (hb2 n))).1
      (intervalIntegrable_rightSlope hg (ha0 n) ((ha2 n).trans (hb2 n)) (hb1 n))
  · have h := integral_abs_rightSlope_le hg hnn (ha0 n) (ha2 n) (hb2 n) (hb1 n)
    rw [intervalIntegral.integral_of_le ((ha2 n).trans (hb2 n))] at h
    simpa [Real.norm_eq_abs] using h

theorem intervalIntegrable_rightSlope_zero (hg : ConcaveOn ℝ (Ioc (0 : ℝ) 1) g)
    (hnn : ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ g x) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    IntervalIntegrable (rightSlope g) volume 0 s :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hs0).2
    ((integrableOn_rightSlope hg hnn).mono_set (Ioc_subset_Ioc_right hs1))

/-- **Integral representation inside `(0, 1)`.** For `g` concave and nonnegative on `(0, 1]` and
`0 < s < 1`, `g s = limitAtZero g + ∫_0^s rightSlope g`. At `s = 1` only the inequality
`le_limitAtZero_add_integral_one` holds. -/
theorem eq_limitAtZero_add_integral (hg : ConcaveOn ℝ (Ioc (0 : ℝ) 1) g)
    (hnn : ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ g x) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    g s = limitAtZero g + ∫ q in (0 : ℝ)..s, rightSlope g q := by
  have h1 := intervalIntegrable_rightSlope_zero hg hnn (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hmid : ∫ q in (1 / 2 : ℝ)..s, rightSlope g q = g s - g (1 / 2) := by
    rcases le_total (1 / 2 : ℝ) s with h | h
    · exact integral_rightSlope_eq hg (by norm_num) h hs1
    · rw [intervalIntegral.integral_symm, integral_rightSlope_eq hg hs0 h (by norm_num)]
      ring
  have h2 : IntervalIntegrable (rightSlope g) volume (1 / 2) s := by
    rcases le_total (1 / 2 : ℝ) s with h | h
    · exact intervalIntegrable_rightSlope hg (by norm_num) h hs1
    · exact (intervalIntegrable_rightSlope hg hs0 h (by norm_num)).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, hmid, limitAtZero]
  ring

/-- For `g` concave and nonnegative on `(0, 1]`, the primitive `s ↦ ∫_0^s rightSlope g` is
continuous on `[0, 1]`. -/
theorem continuousOn_primitive_rightSlope (hg : ConcaveOn ℝ (Ioc (0 : ℝ) 1) g)
    (hnn : ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ g x) :
    ContinuousOn (fun s => ∫ q in (0 : ℝ)..s, rightSlope g q) (Icc 0 1) := by
  have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := 1)
    (f := rightSlope g) (by
      rw [uIcc_of_le zero_le_one]
      rw [integrableOn_Icc_iff_integrableOn_Ioc]
      exact integrableOn_rightSlope hg hnn)
  rwa [uIcc_of_le zero_le_one] at h

/-- **`limitAtZero g` is the limit of `g` at `0+`** for `g` concave and nonnegative on
`(0, 1]`. -/
theorem tendsto_limitAtZero (hg : ConcaveOn ℝ (Ioc (0 : ℝ) 1) g)
    (hnn : ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ g x) : Tendsto g (𝓝[>] 0) (𝓝 (limitAtZero g)) := by
  have hc := (continuousOn_primitive_rightSlope hg hnn) 0 ⟨le_rfl, zero_le_one⟩
  have hmem : Icc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
    mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Icc_self
  have hF : Tendsto (fun s => ∫ q in (0 : ℝ)..s, rightSlope g q) (𝓝[>] 0) (𝓝 0) := by
    have := (hc.mono_of_mem_nhdsWithin hmem).tendsto
    simpa using this
  have hev : (fun s => limitAtZero g + ∫ q in (0 : ℝ)..s, rightSlope g q) =ᶠ[𝓝[>] 0] g := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    exact (eq_limitAtZero_add_integral hg hnn hs.1 hs.2).symm
  have := hF.const_add (limitAtZero g)
  rw [add_zero] at this
  exact this.congr' hev

/-- For `g` concave and nonnegative on `(0, 1]`, `0 ≤ limitAtZero g`. -/
theorem limitAtZero_nonneg (hg : ConcaveOn ℝ (Ioc (0 : ℝ) 1) g)
    (hnn : ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ g x) : 0 ≤ limitAtZero g :=
  ge_of_tendsto (tendsto_limitAtZero hg hnn) (by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs using hnn s ⟨hs.1, hs.2.le⟩)

/-- **At the right endpoint, an inequality.** For `g` concave and nonnegative on `(0, 1]`,
`g 1 ≤ limitAtZero g + ∫_0^1 rightSlope g`. A concave curve can drop at `1`, and then the
inequality is strict: for the curve equal to `1` on `(0, 1)` and `0` at `1`, the left side is `0`
and the right side `1`. -/
theorem le_limitAtZero_add_integral_one (hg : ConcaveOn ℝ (Ioc (0 : ℝ) 1) g)
    (hnn : ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ g x) :
    g 1 ≤ limitAtZero g + ∫ q in (0 : ℝ)..1, rightSlope g q := by
  have hc := (continuousOn_primitive_rightSlope hg hnn) 1 ⟨zero_le_one, le_rfl⟩
  have hmem : Icc (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
    mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self
  have hF := (hc.mono_of_mem_nhdsWithin hmem).tendsto
  -- the chord bound `g s ≥ g 1 + 2 (1 - s) (g (1/2) - g 1)` for `s ∈ [1/2, 1)`
  have hchord : ∀ s ∈ Ioo (1 / 2 : ℝ) 1,
      g 1 ≤ limitAtZero g + (∫ q in (0 : ℝ)..s, rightSlope g q) -
        2 * (1 - s) * (g (1 / 2) - g 1) := by
    intro s hs
    have hl : (0 : ℝ) ≤ 2 * (1 - s) := by linarith [hs.2]
    have hr : (0 : ℝ) ≤ 2 * s - 1 := by linarith [hs.1]
    have hc' := hg.2 (show (1 / 2 : ℝ) ∈ Ioc 0 1 by norm_num)
      (show (1 : ℝ) ∈ Ioc 0 1 from ⟨zero_lt_one, le_rfl⟩) hl hr (by ring)
    have hpt : (2 * (1 - s)) • (1 / 2 : ℝ) + (2 * s - 1) • (1 : ℝ) = s := by
      simp only [smul_eq_mul]; ring
    rw [hpt] at hc'
    simp only [smul_eq_mul] at hc'
    rw [← eq_limitAtZero_add_integral hg hnn (by linarith [hs.1]) hs.2]
    nlinarith
  have hlim : Tendsto (fun s => limitAtZero g + (∫ q in (0 : ℝ)..s, rightSlope g q) -
      2 * (1 - s) * (g (1 / 2) - g 1)) (𝓝[<] 1)
      (𝓝 (limitAtZero g + (∫ q in (0 : ℝ)..1, rightSlope g q) -
        2 * (1 - 1) * (g (1 / 2) - g 1))) := by
    refine (hF.const_add _).sub ?_
    exact ((tendsto_const_nhds.sub tendsto_id).const_mul 2 |>.mul tendsto_const_nhds).mono_left
      nhdsWithin_le_nhds
  have h := ge_of_tendsto hlim (by
    filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with s hs
    exact hchord s hs)
  simpa using h

end ConcaveFTC

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
