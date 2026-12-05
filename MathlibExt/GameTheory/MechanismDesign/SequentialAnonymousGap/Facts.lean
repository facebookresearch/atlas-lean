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

Jin, Lu, Tang and Xiao, *Tight revenue gaps among simple mechanisms*, Appendix A.2, A.3 and C.5,
for the functions `R = Rgap` and `Q` of `SequentialAnonymousGap.Constant`. Facts 2 and 3 are weak
inequalities. The results are analytic estimates about `R` and `Q`: no pricing
mechanism, revenue or benchmark appears in this file.

* Fact 2 (`fact_two`): for `1 < x ≤ y`, `(1 - 1/x)(e^{R x - R y} - 1) ≤ (R x - R y) - (Q x - Q y)`;
* Fact 3 (`fact_three`): for `1 < x ≤ y`, `e^{Q x - Q y} - 1 ≤ (e^{R x - R y} - 1)/x`;
* `fact_two_top`, `fact_three_top`: the limits `y → ∞`, where `R y → 0` and `Q y → 0`. The source
  writes them with the convention `R(∞) = Q(∞) = 0`; here they are limits, not values of `Rgap`
  and `Q` at a real point.

For `y > 1`, `Φ(y) = (y - 1)(1 - e^{-Q y}) + ∫_{(y, ∞)} (1 - e^{-Q})` (`potential`) is the
integrated-by-parts form of the source's improper Riemann–Stieltjes integral
`∫_y^∞ (t - 1) d(e^{-Q t}) = ∫_y^∞ (t - 1)(-Q'(t)) e^{-Q t} dt`; that identity is not proved here,
and the estimates of Lemma 4 are stated for `Φ` directly (`step_le_potential`,
`base_le_potential`, `potential_le`).
-/

open MeasureTheory Set Filter Real Topology

namespace MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap

open MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant
  (neg_log_le_inv strictAntiOn_Q tendsto_Q_atTop continuousOn_integrand integrableOn_integrand)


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

/-- **The auxiliary function of Fact 2 is monotone.** For `x > 1`, `t ↦ (1 - 1/t) e^{R(t)}` is
monotone on `[x, ∞)`.

Remark, from the source's proof and not part of this statement: the logarithm of this function is
the source's `g(t) = ln(1 - t⁻¹) - t ln(1 - t⁻²)`, and the source shows
`g'(t) = -ln(1 - t⁻²) - 1/(t(t + 1)) ≥ 0`.

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms",
arXiv:1804.00480v2, Appendix A.2 (proof of Fact 2). -/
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

/-- **The auxiliary function of Fact 3 is monotone.** For `x > 1`, `t ↦ t e^{Q(t) - R(t)}` is
monotone on `[x, ∞)`.

Remark, from the source's proof and not part of this statement: this is the source's
`h(t) = t e^{Q(t) - R(t)}`, and the source shows
`h'(t) = e^{Q(t) - R(t)}(1 + (t - 1)(-R'(t))) ≥ 0`.

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms",
arXiv:1804.00480v2, Appendix A.3 (proof of Fact 3). -/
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

/-- **Fact 2.** For `1 < x ≤ y`,
`(1 - 1/x)(e^{R(x) - R(y)} - 1) ≤ (R(x) - R(y)) - (Q(x) - Q(y))`, that is `G(x, y) ≤ 0` for the
source's `G(x, y) = (1 - x⁻¹)(e^{R(x) - R(y)} - 1) + (R(y) - R(x)) - (Q(y) - Q(x))`. The
inequality is weak; equality holds at `y = x`. In the proof of Lemma 4 it bounds the left side of
(10).

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms",
arXiv:1804.00480v2, Fact 2 (Appendix A.2). -/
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

/-- **Fact 3.** For `1 < x ≤ y`, `e^{Q(x) - Q(y)} - 1 ≤ (e^{R(x) - R(y)} - 1)/x`, that is
`H(x, y) ≥ 0` for the source's `H(x, y) = x⁻¹(e^{R(x) - R(y)} - 1) - (e^{Q(x) - Q(y)} - 1)`. The
inequality is weak; equality holds at `y = x`. In the proof of Lemma 4 it gives (11).

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms",
arXiv:1804.00480v2, Fact 3 (Appendix A.3). -/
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

/-- **Fact 2 at `y → ∞`.** For `x > 1`, `(1 - 1/x)(e^{R(x)} - 1) ≤ R(x) - Q(x)`. This is the
limit of `fact_two` as `y → ∞`, using `R(y) → 0` and `Q(y) → 0`; the source states it as the case
`y = ∞` with `R(∞) = Q(∞) = 0` (the first step `k = 1`, `v₀ = ∞`, of Lemma 4). It is not
`fact_two` at any real `y`.

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms",
arXiv:1804.00480v2, Fact 2 and Fact 1, part 2; Appendix C.5. -/
theorem fact_two_top {x : ℝ} (hx : 1 < x) :
    (1 - 1 / x) * (exp (Rgap x) - 1) ≤ Rgap x - Q x := by
  have h : Tendsto (fun y => (Rgap x - Rgap y) - (Q x - Q y) -
      (1 - 1 / x) * (exp (Rgap x - Rgap y) - 1)) atTop
      (𝓝 ((Rgap x - 0) - (Q x - 0) - (1 - 1 / x) * (exp (Rgap x - 0) - 1))) := by
    have hR := tendsto_Rgap_atTop
    have hQ := tendsto_Q_atTop
    exact (((tendsto_const_nhds.sub hR).sub (tendsto_const_nhds.sub hQ)).sub
      (tendsto_const_nhds.mul (((tendsto_const_nhds.sub hR).rexp).sub_const 1)))
  have := ge_of_tendsto h (b := 0) (by
    filter_upwards [eventually_ge_atTop x] with y hy
    linarith [fact_two hx hy])
  simp only [sub_zero] at this
  linarith

/-- **Fact 3 at `y → ∞`.** For `x > 1`, `e^{Q(x)} - 1 ≤ (e^{R(x)} - 1)/x`. This is the limit of
`fact_three` as `y → ∞`, using `R(y) → 0` and `Q(y) → 0`; the source uses it as the case `y = ∞`
with `R(∞) = Q(∞) = 0`. It is not `fact_three` at any real `y`.

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms",
arXiv:1804.00480v2, Fact 3 and Fact 1, part 2; Appendix C.5. -/
theorem fact_three_top {x : ℝ} (hx : 1 < x) :
    exp (Q x) - 1 ≤ (exp (Rgap x) - 1) / x := by
  have h : Tendsto (fun y => (exp (Rgap x - Rgap y) - 1) / x - (exp (Q x - Q y) - 1)) atTop
      (𝓝 ((exp (Rgap x - 0) - 1) / x - (exp (Q x - 0) - 1))) := by
    have hR := tendsto_Rgap_atTop
    have hQ := tendsto_Q_atTop
    exact ((((tendsto_const_nhds.sub hR).rexp).sub_const 1).div_const x).sub
      (((tendsto_const_nhds.sub hQ).rexp).sub_const 1)
  have := ge_of_tendsto h (b := 0) (by
    filter_upwards [eventually_ge_atTop x] with y hy
    linarith [fact_three hx hy])
  simp only [sub_zero] at this
  linarith

/-! ### The integrand and the potential -/

lemma gapIntegrand_nonneg {t : ℝ} (ht : 1 < t) : 0 ≤ integrand t :=
  (AnonymousPricingConstant.integrand_pos ht).le

lemma gapIntegrand_le_one (t : ℝ) : integrand t ≤ 1 := by
  unfold integrand; linarith [exp_pos (-Q t)]

lemma gapIntegrand_le {t : ℝ} (ht : 2 ≤ t) : integrand t ≤ 2 * t ^ (-2 : ℝ) := by
  have ht1 : 1 < t := by linarith
  unfold integrand
  have h1 : 1 - exp (-Q t) ≤ Q t := by linarith [add_one_le_exp (-Q t)]
  have h2 := Qgap_le ht1
  have h3 := neg_log_le_inv ht1
  have h4 : 1 / (t ^ 2 - 1) ≤ 2 * t ^ (-2 : ℝ) := by
    rw [rpow_neg (by linarith), rpow_two, ← div_eq_mul_inv,
      div_le_div_iff₀ (by nlinarith) (by positivity)]
    nlinarith
  linarith

/-- **The potential.** `Φ(y) = (y - 1)(1 - e^{-Q(y)}) + ∫_{(y, ∞)} (1 - e^{-Q(t)}) dt`, a total
function of `y`. For `y > 1` it is the integration-by-parts form of the source's
`∫_y^∞ (t - 1) d(e^{-Q(t)})`; that identity with the Stieltjes integral is not proved here.

For the spectral instance with lowest price `vₙ > 1`, the virtual welfare `W` has distribution
function `e^{-Q(t)}` for `t ≥ vₙ`, with the remaining mass `e^{-Q(vₙ)}` at `W = 1`. For
`y ≥ vₙ`, `Φ(y)` represents `E[(W - 1) 1{W > y}]`, and `Φ(vₙ)` represents `E[(W - 1)₊]`.
For `1 ≤ y < vₙ`, both the CDF and this truncated expectation are constant, unlike their
analytic continuations on `(1, vₙ)`. If the lowest price is `1`, the endpoint CDF is given by
the right limit `0` of `e^{-Q(t)}`, not by evaluating the total real expression at `1`.

At `y = 1` the factor `y - 1` vanishes, so `Φ(1) = ∫_{(1, ∞)} (1 - e^{-Q}) = C* - 2` whatever the
value of the total function `Q` at `1`. This is the full integral of the source's final upper
bound, which writes it as `∫_1^∞ (x - 1)(-Q'(x)) e^{-Q(x)} dx`; that form has no boundary term
at `1` in the limit, since `0 ≤ (x - 1)(1 - e^{-Q(x)}) ≤ x - 1` for `x > 1`. It is not the
spectral expectation of an instance with `vₙ > 1`.

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms",
arXiv:1804.00480v2, Section 3.2 (the spectral instance after Lemma 4, and the final upper bound). -/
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
    (integrableOn_integrand.mono_set (Ioi_subset_Ioi hy'.le)) hyy
  linarith

/-- **The potential is at most `C* - 2`.** For `y > 1`, `Φ(y) ≤ ∫_{(1, ∞)} (1 - e^{-Q})`, which is
`cStar - 2`. This is the source's step `∫_{vₙ}^∞ ≤ ∫_1^∞` (as `vₙ ≥ 1`) in the final display of
the upper bound; the proof uses that `Q` decreases, so `1 - e^{-Q}` is at least its value at `y`
on `(1, y]`. At `y = 1` equality holds, as the factor `y - 1` vanishes.

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms",
arXiv:1804.00480v2, Section 3.2, the display after Lemma 4. -/
theorem potential_le {y : ℝ} (hy : 1 < y) : potential y ≤ ∫ t in Ioi 1, integrand t := by
  have hsplit := intervalIntegral.integral_Ioi_sub_Ioi integrableOn_integrand hy.le
  have hmono : (y - 1) * integrand y ≤ ∫ t in (1 : ℝ)..y, integrand t := by
    rw [intervalIntegral.integral_of_le hy.le]
    have hi : IntegrableOn integrand (Ioc 1 y) :=
      integrableOn_integrand.mono_set Ioc_subset_Ioi_self
    have h := setIntegral_mono_on (integrableOn_const (C := integrand y)
      (by simp [Real.volume_Ioc])) hi measurableSet_Ioc (fun t ht => by
        have hq : Q y ≤ Q t := strictAntiOn_Q.antitoneOn ht.1 hy ht.2
        unfold integrand
        have := exp_le_exp.2 (show -Q t ≤ -Q y by linarith)
        linarith)
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hy.le, smul_eq_mul] at h
    exact h
  unfold potential
  linarith

/-- **The analytic step of Lemma 4.** For `1 < y' ≤ y`,
`e^{-Q(y')}((R(y') - R(y)) - (Q(y') - Q(y))) ≤ Φ(y') - Φ(y)`. With `y' = vₖ`, `y = vₖ₋₁`, the
factor `(R(vₖ) - R(vₖ₋₁)) - (Q(vₖ) - Q(vₖ₋₁))` bounds the left side of (10) by Fact 2, and
`e^{-Q(vₖ)}` bounds the product in (11) by Fact 3. The source states Lemma 4 for a
triangular instance that satisfies (C3.3), with the Stieltjes integral
`∫_{vₖ}^{vₖ₋₁} (x - 1) d(e^{-Q(x)})` on the right; here only the analytic estimate is proved,
with the integrated potential `Φ` on the right.

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms",
arXiv:1804.00480v2, Lemma 4 (Appendix C.5). -/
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
          refine continuousOn_integrand.mono fun t ht => ?_
          rw [uIcc_of_le hz] at ht
          exact lt_of_lt_of_le hy' ht.1
        · exact continuousOn_integrand.stronglyMeasurableAtFilter isOpen_Ioi z hz1
        · exact continuousOn_integrand.continuousAt (Ioi_mem_nhds hz1)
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
      have hq : Q z ≤ Q y' := (strictAntiOn_Q hy' hz1 hz).le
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

/-- **The analytic first step of Lemma 4.** For `x > 1`, `e^{-Q(x)}(R(x) - Q(x)) ≤ Φ(x)`. This is
the limit of `step_le_potential` as `y → ∞` (`R(y), Q(y) → 0` and `Φ(y) ≥ 0`), the source's step
`k = 1` with `v₀ = ∞`; it is not `step_le_potential` at a real `y`.

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms",
arXiv:1804.00480v2, Lemma 4 (Appendix C.5) and Fact 1, part 2. -/
theorem base_le_potential {x : ℝ} (hx : 1 < x) :
    exp (-Q x) * (Rgap x - Q x) ≤ potential x := by
  have h : Tendsto (fun y => exp (-Q x) * ((Rgap x - Rgap y) - (Q x - Q y))) atTop
      (𝓝 (exp (-Q x) * ((Rgap x - 0) - (Q x - 0)))) :=
    tendsto_const_nhds.mul ((tendsto_const_nhds.sub tendsto_Rgap_atTop).sub
      (tendsto_const_nhds.sub tendsto_Q_atTop))
  have := le_of_tendsto h (b := potential x) (by
    filter_upwards [eventually_ge_atTop x] with y hy
    have h1 := step_le_potential hx hy
    have h2 := potential_nonneg (lt_of_lt_of_le hx hy)
    linarith)
  simpa using this

end MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap
