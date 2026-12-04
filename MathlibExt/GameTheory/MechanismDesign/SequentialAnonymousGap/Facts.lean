/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap.Constant
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

/-!
# Facts 2 and 3 and the potential

Jin, Lu, Tang and Xiao, Appendix A.2, A.3 and C.5. For `1 < x ≤ y`:

* Fact 2: `(1 - 1/x)(e^{R x - R y} - 1) ≤ (R x - R y) - (Q x - Q y)`;
* Fact 3: `e^{Q x - Q y} - 1 ≤ (e^{R x - R y} - 1) / x`;

and the limits `y → ∞` of both. The potential
`Φ(y) = (y - 1)(1 - e^{-Q y}) + ∫_{(y, ∞)} (1 - e^{-Q})` replaces the improper
Riemann–Stieltjes integral `∫_y^∞ (t - 1) d(e^{-Q t})` of Lemma 4.
-/

open MeasureTheory Set Filter Real Topology

namespace MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap

section Monotone

lemma monotoneOn_Ici_of_hasDerivAt {f f' : ℝ → ℝ} {a : ℝ}
    (hf : ∀ y, a ≤ y → HasDerivAt f (f' y) y) (h : ∀ y, a < y → 0 ≤ f' y) :
    MonotoneOn f (Ici a) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici a)
    (fun y hy => (hf y hy).continuousAt.continuousWithinAt)
  · intro y hy
    rw [interior_Ici] at hy
    exact (hf y (le_of_lt hy)).differentiableAt.differentiableWithinAt
  · intro y hy
    rw [interior_Ici] at hy
    rw [(hf y (le_of_lt hy)).deriv]; exact h y hy

lemma antitoneOn_Ici_of_hasDerivAt {f f' : ℝ → ℝ} {a : ℝ}
    (hf : ∀ y, a ≤ y → HasDerivAt f (f' y) y) (h : ∀ y, a < y → f' y ≤ 0) :
    AntitoneOn f (Ici a) := by
  have := monotoneOn_Ici_of_hasDerivAt (f := fun y => -f y) (f' := fun y => -f' y)
    (fun y hy => (hf y hy).neg) (fun y hy => by linarith [h y hy])
  intro u hu v hv huv
  have := this hu hv huv
  simp only at this
  linarith

end Monotone

section Auxiliary

/-- `t ↦ (1 - 1/t) e^{R t}` is monotone on `(1, ∞)`. -/
lemma monotoneOn_kfun {x : ℝ} (hx : 1 < x) :
    MonotoneOn (fun t => (1 - 1 / t) * exp (Rgap t)) (Ici x) := by
  apply monotoneOn_Ici_of_hasDerivAt
    (f' := fun t => (1 / t ^ 2) * exp (Rgap t) + (1 - 1 / t) * (exp (Rgap t) * dRgap t))
  · intro t ht
    have ht1 : 1 < t := lt_of_lt_of_le hx ht
    have h1 : HasDerivAt (fun t : ℝ => 1 - 1 / t) (1 / t ^ 2) t := by
      have := (hasDerivAt_inv (by linarith : t ≠ 0)).const_sub 1
      convert this using 1
      · funext s; simp [one_div]
      · ring
    exact h1.mul ((hasDerivAt_Rgap ht1).exp)
  · intro t ht
    have ht1 : 1 < t := lt_of_lt_of_le hx ht.le
    have he := exp_pos (Rgap t)
    have hA : (t ^ 2)⁻¹ ≤ -log (1 - (t ^ 2)⁻¹) := le_neg_log_one_sub (inv_sq_lt_one ht1)
    have hb : 1 / t ^ 2 + (1 - 1 / t) * ((t ^ 2)⁻¹ - 2 / (t ^ 2 - 1)) =
        (t - 1) / (t ^ 3 * (t + 1)) := by
      have : t ^ 2 - 1 ≠ 0 := by nlinarith
      have : t + 1 ≠ 0 := by linarith
      have : t ≠ 0 := by linarith
      field_simp
      ring
    have hb0 : 0 ≤ (t - 1) / (t ^ 3 * (t + 1)) := div_nonneg (by linarith) (by positivity)
    have h1t : 0 ≤ 1 - 1 / t := by
      rw [sub_nonneg, div_le_one (by linarith)]; linarith
    have : 0 ≤ 1 / t ^ 2 + (1 - 1 / t) * dRgap t := by
      unfold dRgap
      nlinarith [mul_nonneg h1t (sub_nonneg.2 hA)]
    have e : 1 / t ^ 2 * exp (Rgap t) + (1 - 1 / t) * (exp (Rgap t) * dRgap t) =
        exp (Rgap t) * (1 / t ^ 2 + (1 - 1 / t) * dRgap t) := by ring
    rw [e]; positivity

/-- `t ↦ t e^{Q t - R t}` is monotone on `(1, ∞)`. -/
lemma monotoneOn_hfun {x : ℝ} (hx : 1 < x) :
    MonotoneOn (fun t => t * exp (Q t - Rgap t)) (Ici x) := by
  apply monotoneOn_Ici_of_hasDerivAt
    (f' := fun t => 1 * exp (Q t - Rgap t) +
      t * (exp (Q t - Rgap t) * (dRgap t / t - dRgap t)))
  · intro t ht
    have ht1 : 1 < t := lt_of_lt_of_le hx ht
    exact (hasDerivAt_id t).mul (((hasDerivAt_Qgap ht1).sub (hasDerivAt_Rgap ht1)).exp)
  · intro t ht
    have ht1 : 1 < t := lt_of_lt_of_le hx ht.le
    have hd := dRgap_neg ht1
    have e : 1 * exp (Q t - Rgap t) + t * (exp (Q t - Rgap t) * (dRgap t / t - dRgap t)) =
        exp (Q t - Rgap t) * (1 + (t - 1) * -dRgap t) := by
      field_simp; ring
    rw [e]
    apply mul_nonneg (exp_pos _).le
    nlinarith

end Auxiliary

/-- **Fact 2.** -/
theorem fact_two {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    (1 - 1 / x) * (exp (Rgap x - Rgap y) - 1) ≤ (Rgap x - Rgap y) - (Q x - Q y) := by
  set G : ℝ → ℝ := fun y =>
    (1 - 1 / x) * (exp (Rgap x - Rgap y) - 1) + (Rgap y - Rgap x) - (Q y - Q x) with hG
  have hanti : AntitoneOn G (Ici x) := by
    apply antitoneOn_Ici_of_hasDerivAt
      (f' := fun y => (1 - 1 / x) * (exp (Rgap x - Rgap y) * (0 - dRgap y)) + dRgap y - dRgap y / y)
    · intro y hy
      have hy1 : 1 < y := lt_of_lt_of_le hx hy
      have := ((((hasDerivAt_const y (Rgap x)).sub (hasDerivAt_Rgap hy1)).exp.sub_const 1).const_mul
        (1 - 1 / x)).add ((hasDerivAt_Rgap hy1).sub_const (Rgap x)) |>.sub
        ((hasDerivAt_Qgap hy1).sub_const (Q x))
      convert this using 1
    · intro y hy
      have hy1 : 1 < y := lt_of_lt_of_le hx hy.le
      have hk := monotoneOn_kfun hx (mem_Ici.2 le_rfl) (le_of_lt hy : x ≤ y) hy.le
      simp only at hk
      have hd := dRgap_neg hy1
      have hy0 : 0 < y := by linarith
      -- `(1 - 1/x) e^{R x - R y} ≤ 1 - 1/y`
      have hk' : (1 - 1 / x) * exp (Rgap x - Rgap y) ≤ 1 - 1 / y := by
        rw [exp_sub]
        have hey := exp_pos (Rgap y)
        rw [← mul_div_assoc, div_le_iff₀ hey]
        exact hk
      have e : (1 - 1 / x) * (exp (Rgap x - Rgap y) * (0 - dRgap y)) + dRgap y - dRgap y / y =
          (-dRgap y) * ((1 - 1 / x) * exp (Rgap x - Rgap y) - (1 - 1 / y)) := by
        field_simp; ring
      rw [e]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have h := hanti (mem_Ici.2 le_rfl) hxy hxy
  simp only [hG, sub_self, exp_zero, mul_zero, add_zero] at h
  linarith

/-- **Fact 3.** -/
theorem fact_three {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    exp (Q x - Q y) - 1 ≤ (exp (Rgap x - Rgap y) - 1) / x := by
  set H : ℝ → ℝ := fun y => (exp (Rgap x - Rgap y) - 1) / x - (exp (Q x - Q y) - 1)
    with hH
  have hmono : MonotoneOn H (Ici x) := by
    apply monotoneOn_Ici_of_hasDerivAt
      (f' := fun y => exp (Rgap x - Rgap y) * (0 - dRgap y) / x -
        exp (Q x - Q y) * (0 - dRgap y / y))
    · intro y hy
      have hy1 : 1 < y := lt_of_lt_of_le hx hy
      have := ((((hasDerivAt_const y (Rgap x)).sub (hasDerivAt_Rgap hy1)).exp.sub_const 1).div_const
        x).sub (((hasDerivAt_const y (Q x)).sub (hasDerivAt_Qgap hy1)).exp.sub_const 1)
      convert this using 1
    · intro y hy
      have hy1 : 1 < y := lt_of_lt_of_le hx hy.le
      have hh := monotoneOn_hfun hx (mem_Ici.2 le_rfl) (le_of_lt hy : x ≤ y) hy.le
      simp only at hh
      have hd := dRgap_neg hy1
      have hy0 : 0 < y := by linarith
      have hx0 : 0 < x := by linarith
      -- `e^{Q x - Q y} ≤ (y / x) e^{R x - R y}`
      have key : exp (Q x - Q y) ≤ y / x * exp (Rgap x - Rgap y) := by
        have e1 : exp (Q x - Q y) =
            x * exp (Q x - Rgap x) * exp (Rgap x - Q y) / x := by
          rw [mul_assoc, ← exp_add]; field_simp; ring_nf
        have e2 : y / x * exp (Rgap x - Rgap y) =
            y * exp (Q y - Rgap y) * exp (Rgap x - Q y) / x := by
          rw [mul_assoc, ← exp_add]; field_simp; ring_nf
        rw [e1, e2]
        apply div_le_div_of_nonneg_right _ hx0.le
        exact mul_le_mul_of_nonneg_right hh (exp_pos _).le
      have e : exp (Rgap x - Rgap y) * (0 - dRgap y) / x -
          exp (Q x - Q y) * (0 - dRgap y / y) =
          (-dRgap y / y) * (y / x * exp (Rgap x - Rgap y) - exp (Q x - Q y)) := by
        field_simp; ring
      rw [e]
      exact mul_nonneg (div_nonneg (by linarith) hy0.le) (by linarith)
  have h := hmono (mem_Ici.2 le_rfl) hxy hxy
  simp only [hH, sub_self, exp_zero, zero_div] at h
  linarith

/-- Fact 2 with `y = ∞`. -/
theorem fact_two_top {x : ℝ} (hx : 1 < x) :
    (1 - 1 / x) * (exp (Rgap x) - 1) ≤ Rgap x - Q x := by
  have h : Tendsto (fun y => (Rgap x - Rgap y) - (Q x - Q y) -
      (1 - 1 / x) * (exp (Rgap x - Rgap y) - 1)) atTop
      (𝓝 ((Rgap x - 0) - (Q x - 0) - (1 - 1 / x) * (exp (Rgap x - 0) - 1))) := by
    have hR := tendsto_Rgap_atTop
    have hQ := tendsto_Qgap_atTop
    exact (((tendsto_const_nhds.sub hR).sub (tendsto_const_nhds.sub hQ)).sub
      (tendsto_const_nhds.mul (((tendsto_const_nhds.sub hR).rexp).sub_const 1)))
  have := ge_of_tendsto h (b := 0) (by
    filter_upwards [eventually_ge_atTop x] with y hy
    linarith [fact_two hx hy])
  simp only [sub_zero] at this
  linarith

/-- Fact 3 with `y = ∞`. -/
theorem fact_three_top {x : ℝ} (hx : 1 < x) :
    exp (Q x) - 1 ≤ (exp (Rgap x) - 1) / x := by
  have h : Tendsto (fun y => (exp (Rgap x - Rgap y) - 1) / x - (exp (Q x - Q y) - 1)) atTop
      (𝓝 ((exp (Rgap x - 0) - 1) / x - (exp (Q x - 0) - 1))) := by
    have hR := tendsto_Rgap_atTop
    have hQ := tendsto_Qgap_atTop
    exact ((((tendsto_const_nhds.sub hR).rexp).sub_const 1).div_const x).sub
      (((tendsto_const_nhds.sub hQ).rexp).sub_const 1)
  have := ge_of_tendsto h (b := 0) (by
    filter_upwards [eventually_ge_atTop x] with y hy
    linarith [fact_three hx hy])
  simp only [sub_zero] at this
  linarith

/-! ### The integrand and the potential -/

lemma continuousOn_gapIntegrand : ContinuousOn integrand (Ioi 1) :=
  continuousOn_const.sub (continuousOn_Qgap.neg.rexp)

lemma gapIntegrand_nonneg {t : ℝ} (ht : 1 < t) : 0 ≤ integrand t := by
  unfold integrand
  have := Qgap_pos ht
  rw [sub_nonneg, exp_le_one_iff]; linarith

lemma gapIntegrand_le_one (t : ℝ) : integrand t ≤ 1 := by
  unfold integrand; linarith [exp_pos (-Q t)]

lemma gapIntegrand_le {t : ℝ} (ht : 2 ≤ t) : integrand t ≤ 2 * t ^ (-2 : ℝ) := by
  have ht1 : 1 < t := by linarith
  unfold integrand
  have h1 : 1 - exp (-Q t) ≤ Q t := by linarith [add_one_le_exp (-Q t)]
  have h2 := Qgap_le ht1
  have h3 := neg_log_one_sub_inv_sq_le ht1
  have h4 : 1 / (t ^ 2 - 1) ≤ 2 * t ^ (-2 : ℝ) := by
    rw [rpow_neg (by linarith), rpow_two, ← div_eq_mul_inv,
      div_le_div_iff₀ (by nlinarith) (by positivity)]
    nlinarith
  linarith

lemma integrableOn_gapIntegrand : IntegrableOn integrand (Ioi 1) := by
  have hsplit : Ioi (1 : ℝ) = Ioc 1 2 ∪ Ioi 2 := (Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_const (C := (1 : ℝ)) (by simp [Real.volume_Ioc])).mono'
      ((continuousOn_gapIntegrand.mono Ioc_subset_Ioi_self).aestronglyMeasurable
        measurableSet_Ioc) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun t ht => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (gapIntegrand_nonneg ht.1)]
    exact gapIntegrand_le_one t
  · have hi : IntegrableOn (fun t : ℝ => 2 * t ^ (-2 : ℝ)) (Ioi 2) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)).const_mul 2
    refine hi.mono' ((continuousOn_gapIntegrand.mono
      (Ioi_subset_Ioi (by norm_num))).aestronglyMeasurable measurableSet_Ioi) ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun t (ht : 2 < t) => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (gapIntegrand_nonneg (by linarith))]
    exact gapIntegrand_le ht.le

/-- The potential `Φ(y) = (y - 1)(1 - e^{-Q y}) + ∫_{(y, ∞)} (1 - e^{-Q})`. -/
noncomputable def potential (y : ℝ) : ℝ :=
  (y - 1) * integrand y + ∫ t in Ioi y, integrand t

lemma integral_Ioi_nonneg_of_gt {y : ℝ} (hy : 1 ≤ y) : 0 ≤ ∫ t in Ioi y, integrand t :=
  setIntegral_nonneg measurableSet_Ioi fun _ ht => gapIntegrand_nonneg (lt_of_le_of_lt hy ht)

lemma potential_nonneg {y : ℝ} (hy : 1 < y) : 0 ≤ potential y := by
  unfold potential
  have := gapIntegrand_nonneg hy
  have := integral_Ioi_nonneg_of_gt hy.le
  nlinarith

lemma potential_sub {y' y : ℝ} (hy' : 1 < y') (hyy : y' ≤ y) :
    potential y' - potential y =
      (y' - 1) * integrand y' - (y - 1) * integrand y + ∫ t in y'..y, integrand t := by
  unfold potential
  have := intervalIntegral.integral_Ioi_sub_Ioi
    (integrableOn_gapIntegrand.mono_set (Ioi_subset_Ioi hy'.le)) hyy
  linarith

/-- **The potential bound.** `Φ(y) ≤ C* - 2` for `y > 1`. -/
theorem potential_le {y : ℝ} (hy : 1 < y) : potential y ≤ ∫ t in Ioi 1, integrand t := by
  have hsplit := intervalIntegral.integral_Ioi_sub_Ioi integrableOn_gapIntegrand hy.le
  have hmono : (y - 1) * integrand y ≤ ∫ t in (1 : ℝ)..y, integrand t := by
    rw [intervalIntegral.integral_of_le hy.le]
    have hi : IntegrableOn integrand (Ioc 1 y) :=
      integrableOn_gapIntegrand.mono_set Ioc_subset_Ioi_self
    have h := setIntegral_mono_on (integrableOn_const (C := integrand y)
      (by simp [Real.volume_Ioc])) hi measurableSet_Ioc (fun t ht => by
        have hq : Q y ≤ Q t := strictAntiOn_Qgap.antitoneOn ht.1 hy ht.2
        unfold integrand
        have := exp_le_exp.2 (show -Q t ≤ -Q y by linarith)
        linarith)
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hy.le, smul_eq_mul] at h
    exact h
  unfold potential
  linarith

/-- **One step of Lemma 4.** -/
theorem step_le_potential {y' y : ℝ} (hy' : 1 < y') (hyy : y' ≤ y) :
    exp (-Q y') * ((Rgap y' - Rgap y) - (Q y' - Q y)) ≤ potential y' - potential y := by
  rw [potential_sub hy' hyy]
  set P : ℝ → ℝ := fun y => (y' - 1) * integrand y' - (y - 1) * integrand y +
    (∫ t in y'..y, integrand t) - exp (-Q y') * ((Rgap y' - Rgap y) - (Q y' - Q y))
    with hP
  have hmono : MonotoneOn P (Ici y') := by
    apply monotoneOn_Ici_of_hasDerivAt
      (f' := fun y => 0 - (1 * integrand y + (y - 1) * (0 - exp (-Q y) * -(dRgap y / y))) +
        integrand y - exp (-Q y') * ((0 - dRgap y) - (0 - dRgap y / y)))
    · intro z hz
      have hz1 : 1 < z := lt_of_lt_of_le hy' hz
      have hg : HasDerivAt integrand (0 - exp (-Q z) * -(dRgap z / z)) z := by
        have := ((hasDerivAt_Qgap hz1).neg.exp).const_sub 1
        convert this using 1
        · funext x; simp [integrand]
        · simp only [Pi.neg_apply]; ring
      have hint : HasDerivAt (fun u => ∫ t in y'..u, integrand t) (integrand z) z := by
        apply intervalIntegral.integral_hasDerivAt_right
        · apply ContinuousOn.intervalIntegrable
          refine continuousOn_gapIntegrand.mono fun t ht => ?_
          rw [uIcc_of_le hz] at ht
          exact lt_of_lt_of_le hy' ht.1
        · exact continuousOn_gapIntegrand.stronglyMeasurableAtFilter isOpen_Ioi z hz1
        · exact continuousOn_gapIntegrand.continuousAt (Ioi_mem_nhds hz1)
      have := (((hasDerivAt_const z ((y' - 1) * integrand y')).sub
        (((hasDerivAt_id z).sub_const 1).mul hg)).add hint).sub
        (((((hasDerivAt_const z (Rgap y')).sub (hasDerivAt_Rgap hz1))).sub
          ((hasDerivAt_const z (Q y')).sub (hasDerivAt_Qgap hz1))).const_mul (exp (-Q y')))
      convert this using 1
      · funext u; simp only [hP, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, id]
      · simp only [id]
    · intro z hz
      have hz1 : 1 < z := lt_of_lt_of_le hy' hz.le
      have hd := dRgap_neg hz1
      have hq : Q z ≤ Q y' := (strictAntiOn_Qgap hy' hz1 hz).le
      have he : exp (-Q y') ≤ exp (-Q z) := exp_le_exp.2 (by linarith)
      have hz0 : 0 < z := by linarith
      have e : 0 - (1 * integrand z + (z - 1) * (0 - exp (-Q z) * -(dRgap z / z))) +
          integrand z - exp (-Q y') * ((0 - dRgap z) - (0 - dRgap z / z)) =
          (-dRgap z) * ((z - 1) / z) * (exp (-Q z) - exp (-Q y')) := by
        field_simp; ring
      rw [e]
      apply mul_nonneg (mul_nonneg (by linarith) (div_nonneg (by linarith) hz0.le))
      linarith
  have h := hmono (mem_Ici.2 le_rfl) hyy hyy
  simp only [hP, sub_self, intervalIntegral.integral_same, mul_zero, add_zero] at h
  linarith

/-- **The base step of Lemma 4** (`y = ∞`). -/
theorem base_le_potential {x : ℝ} (hx : 1 < x) :
    exp (-Q x) * (Rgap x - Q x) ≤ potential x := by
  have h : Tendsto (fun y => exp (-Q x) * ((Rgap x - Rgap y) - (Q x - Q y))) atTop
      (𝓝 (exp (-Q x) * ((Rgap x - 0) - (Q x - 0)))) :=
    tendsto_const_nhds.mul ((tendsto_const_nhds.sub tendsto_Rgap_atTop).sub
      (tendsto_const_nhds.sub tendsto_Qgap_atTop))
  have := le_of_tendsto h (b := potential x) (by
    filter_upwards [eventually_ge_atTop x] with y hy
    have h1 := step_le_potential hx hy
    have h2 := potential_nonneg (lt_of_lt_of_le hx hy)
    linarith)
  simpa using this

end MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap
