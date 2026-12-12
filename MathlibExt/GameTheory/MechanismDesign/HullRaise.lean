/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.InterceptHull
public import MathlibExt.GameTheory.MechanismDesign.RightSlopeIntegral
import Mathlib.Analysis.Convex.Continuous

@[expose] public section

/-! # Supporting lines of a concave curve and the raised-intercept hull of a Lemma 2 curve

Throughout, `r : ℝ → ℝ` is a curve on `[0, 1]`; only its values on `[0, 1]` matter. For an
interior quantile `q ∈ (0, 1)`, `rightSlope r q` is the right derivative `∂₊r(q)` (the derivative
within `(q, ∞)`), and `supportIntercept r q = r(q) - ∂₊r(q) q` is the value at `0` of the line
through `(q, r(q))` with that slope.

## Supporting lines (any curve concave on `[0, 1]`)
* `le_support`: for `q ∈ (0, 1)` that line lies above `r` at every point of the closed interval
  `[0, 1]` (no claim outside `[0, 1]`);
* `support_mem_interceptMajorants`: so it is one of the affine majorants defining
  `interceptHull r c` whenever `c ≤ supportIntercept r q`;
* `supportIntercept_mono`, `le_supportIntercept`: on `(0, 1)` the intercept is nondecreasing in
  `q` and at least `r(0)`;
* `affine_of_supportIntercept_le` (with continuity on `[0, 1]`) and its contrapositive
  `exists_supportIntercept_gt`: if every intercept on `(0, Q)` is at most `r(0)`, then `r` is affine
  on the closed interval `[0, Q]`. By contraposition, non-affineness on that interval forces some
  `q₀ ∈ (0, Q)` to have intercept `> r(0)`;
* `lt_price_of_supportIntercept_pos`: if `q₀ < Q ≤ 1`, the quantile `Q` sells at price `β`
  (`β Q ≤ r(Q)`) and the intercept at `q₀` is positive, then `β < r(q₀)/q₀` (strict).

## The raised-intercept hull of a Lemma 2 curve
`interceptHull r c` (from `InterceptHull`) is, at each `q ∈ [0, 1]`, the infimum of `α q + β` over
the threshold-constrained affine majorants: pairs `(α, β)` with `β ≥ c` and `r ≤ α x + β` on
`[0, 1]`. No minimality among concave majorants is claimed. The results below assume the Lemma 2
package: `r` concave and continuous on `[0, 1]`, `r(0) ≥ 0`, a knot `a ∈ (0, 1)`, `r`
nondecreasing on `[0, a]`, and the affine tail `r(q) = r(a) (1 - q)/(1 - a)` on `[a, 1]`.
* `interceptHull_le_add`: for `c > r(0)`, `interceptHull r c ≤ r + (c - r(0))` on `[0, 1]`,
  including both endpoints;
* `interceptHull_eq_of_le_supportIntercept`: if `c ≤ supportIntercept r q₀` for some
  `q₀ ∈ (0, 1)`, the hull equals `r` on `[q₀, 1]` (the hypothesis allows `c ≤ r(0)`);
* `continuousOn_interceptHull`: for `r(0) < c ≤ supportIntercept r q₀` the hull is continuous on
  `[0, 1]`;
* `supportIntercept_eq_of_linear`: on the affine tail, `supportIntercept r q = r(a)/(1 - a)` for
  `q ∈ [a, 1)`;
* `interceptHull_shape`: for `r(0) < c ≤ supportIntercept r q₀` and `c ≤ r(a)`, the hull again
  has the Lemma 2 shape with the same knot `a`.

The source raises the curve by the line segment from `(0, r(0) + Δ)` tangent to the curve
(Figure 6(a)) and keeps the curve beyond the tangent point. Here the raise is `interceptHull`,
the tangency is replaced by the threshold `c ≤ supportIntercept r q₀`, and the statements above are
this library's; the paper states none of them in this form.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, "Tight approximation ratio of anonymous
pricing", STOC 2019, arXiv:1811.00763v1, Lemma 2 (shape of the curves) and §4.3, Case I.1
(first bullet, raising the intercept; Figure 6(a)).
-/

open MeasureTheory Set Filter Topology

namespace MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

variable {r : ℝ → ℝ} {c : ℝ}

/-- The hypotheses of a Lemma 2 curve with peak quantile `a`. -/
private structure LShape (r : ℝ → ℝ) (a : ℝ) : Prop where
  concave : ConcaveOn ℝ (Icc 0 1) r
  cont : ContinuousOn r (Icc 0 1)
  zero_nonneg : 0 ≤ r 0
  pos : 0 < a
  lt_one : a < 1
  mono : MonotoneOn r (Icc 0 a)
  lin : ∀ q ∈ Icc a 1, r q = r a * (1 - q) / (1 - a)

/-- **Supporting line of a concave curve.** If `r` is concave on `[0, 1]` and `q ∈ (0, 1)`, then
for every `y ∈ [0, 1]`, `r(y) ≤ r(q) + ∂₊r(q) (y - q)`, where `∂₊r(q) = rightSlope r q`.

The point `q` must be interior: at an endpoint the one-sided derivative can be infinite or
missing. Mathlib provides the secant comparisons used in the proof
(`ConcaveOn.slope_le_of_hasDerivWithinAt_Ioi`, `ConcaveOn.leftDeriv_le_slope`). -/
theorem le_support (hr : ConcaveOn ℝ (Icc 0 1) r) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) {y : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) : r y ≤ r q + rightSlope r q * (y - q) := by
  have hqI : q ∈ Icc (0 : ℝ) 1 := ⟨hq.1.le, hq.2.le⟩
  rcases lt_trichotomy y q with hlt | heq | hgt
  · have hi : q ∈ interior (Icc (0 : ℝ) 1) := by rw [interior_Icc]; exact hq
    have hl := hr.neg.differentiableWithinAt_Iio_of_mem_interior hi
    have hl' : DifferentiableWithinAt ℝ r (Iio q) q := by simpa using hl.neg
    have h1 := hr.leftDeriv_le_slope hy hqI hlt hl'
    have h2 := (show rightSlope r q ≤ derivWithin r (Iio q) q from by
      simpa only [rightSlope, derivWithin.neg, neg_le_neg_iff] using
        hr.neg.leftDeriv_le_rightDeriv_of_mem_interior hi)
    rw [slope_def_field] at h1
    have hpos : 0 < q - y := by linarith
    have h3 : rightSlope r q ≤ (r q - r y) / (q - y) := h2.trans h1
    rw [le_div_iff₀ hpos] at h3
    nlinarith
  · subst heq; simp
  · have h1 := hr.slope_le_of_hasDerivWithinAt_Ioi hqI hy hgt
      (SingleItemPricing.hasDerivWithinAt_rightSlope
        (hr.subset Ioc_subset_Icc_self (convex_Ioc 0 1)) hq)
    rw [slope_def_field] at h1
    have hpos : 0 < y - q := by linarith
    rw [div_le_iff₀ hpos] at h1
    nlinarith

/-- The value at `0` of the line through `(q, r(q))` with slope `rightSlope r q`: `r(q) - ∂₊r(q)
q`. -/
noncomputable def supportIntercept (r : ℝ → ℝ) (q : ℝ) : ℝ := r q - rightSlope r q * q

/-- **A supporting line is an admissible majorant.** If `r` is concave on `[0, 1]`,
`q ∈ (0, 1)` and `c ≤ supportIntercept r q`, the supporting line at `q`, as the pair
`(∂₊r(q), supportIntercept r q)`, belongs to `interceptMajorants r c`. -/
theorem support_mem_interceptMajorants (hr : ConcaveOn ℝ (Icc 0 1) r)
    {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1)
    (hc : c ≤ supportIntercept r q) :
    (rightSlope r q, supportIntercept r q) ∈ interceptMajorants r c :=
  ⟨hc, fun y hy => by have := le_support hr hq hy; simp only [supportIntercept]; linarith⟩

/-- **Intercepts are nondecreasing.** If `r` is concave on `[0, 1]` and `q ≤ q'` lie in `(0, 1)`,
then `supportIntercept r q ≤ supportIntercept r q'`. -/
theorem supportIntercept_mono (hr : ConcaveOn ℝ (Icc 0 1) r) {q q' : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1)
    (hq' : q' ∈ Ioo (0 : ℝ) 1) (hle : q ≤ q') : supportIntercept r q ≤ supportIntercept r q' := by
  have h1 := le_support hr hq' (⟨hq.1.le, hq.2.le⟩ : q ∈ Icc (0 : ℝ) 1)
  have h2 := antitoneOn_rightSlope hr hq hq' hle
  simp only [supportIntercept]
  nlinarith [hq.1.le]

/-- **Intercepts are at least `r(0)`.** If `r` is concave on `[0, 1]` and `q ∈ (0, 1)`, then
`r(0) ≤ supportIntercept r q`. -/
theorem le_supportIntercept (hr : ConcaveOn ℝ (Icc 0 1) r) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    r 0 ≤ supportIntercept r q := by
  have := le_support hr hq (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)
  simp only [supportIntercept]; linarith

/-- **Affine when no intercept is raised.** If `r` is concave and continuous on `[0, 1]`,
`0 < Q ≤ 1`, and `supportIntercept r q ≤ r(0)` for every `q ∈ (0, Q)`, then there is `m` with
`r(q) = r(0) + m q` for all `q` in the closed interval `[0, Q]`. Continuity is used only to reach
the endpoints `0` and `Q`. -/
theorem affine_of_supportIntercept_le (hr : ConcaveOn ℝ (Icc 0 1) r)
    (hc : ContinuousOn r (Icc 0 1)) {Q : ℝ} (hQ : 0 < Q) (hQ1 : Q ≤ 1)
    (hle : ∀ q ∈ Ioo 0 Q, supportIntercept r q ≤ r 0) :
    ∃ m, ∀ q ∈ Icc 0 Q, r q = r 0 + m * q := by
  have hIoo : ∀ q ∈ Ioo 0 Q, q ∈ Ioo (0 : ℝ) 1 := fun q hq => ⟨hq.1, lt_of_lt_of_le hq.2 hQ1⟩
  -- on `(0, Q)`, `r q = r 0 + ∂₊r(q) q`
  have heq : ∀ q ∈ Ioo 0 Q, r q = r 0 + rightSlope r q * q := fun q hq => by
    have h1 := hle q hq
    have h2 := le_supportIntercept hr (hIoo q hq)
    simp only [supportIntercept] at h1 h2
    linarith
  -- the slope is constant on `(0, Q)`
  set m := rightSlope r (Q / 2)
  have hQ2 : Q / 2 ∈ Ioo 0 Q := ⟨by positivity, by linarith⟩
  have hconst : ∀ q ∈ Ioo 0 Q, rightSlope r q = m := by
    intro q hq
    have key : ∀ x ∈ Ioo 0 Q, ∀ y ∈ Ioo 0 Q, x ≤ y → rightSlope r x ≤ rightSlope r y := by
      intro x hx y hy hxy
      have hs := le_support hr (hIoo y hy) (⟨hx.1.le, (hIoo x hx).2.le⟩ : x ∈ Icc (0 : ℝ) 1)
      rw [heq x hx, heq y hy] at hs
      rcases eq_or_lt_of_le hxy with h | h
      · rw [h]
      · nlinarith [hx.1]
    rcases le_total q (Q / 2) with h | h
    · exact le_antisymm (antitoneOn_rightSlope hr (hIoo q hq) (hIoo _ hQ2) h |> fun h' => by
        have := key q hq _ hQ2 h; linarith) (antitoneOn_rightSlope hr (hIoo q hq) (hIoo _ hQ2) h)
    · exact le_antisymm (antitoneOn_rightSlope hr (hIoo _ hQ2) (hIoo q hq) h)
        (key _ hQ2 q hq h)
  refine ⟨m, ?_⟩
  -- extend from `(0, Q)` to `[0, Q]` by continuity
  have hon : EqOn r (fun q => r 0 + m * q) (Ioo 0 Q) := fun q hq => by
    rw [heq q hq, hconst q hq]
  have hcl : EqOn r (fun q => r 0 + m * q) (closure (Ioo 0 Q)) :=
    hon.of_subset_closure (hc.mono (by rw [closure_Ioo hQ.ne]; exact Icc_subset_Icc le_rfl hQ1))
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) subset_closure le_rfl
  rw [closure_Ioo hQ.ne] at hcl
  exact fun q hq => hcl hq

/-- **A raised supporting line.** If `r` is concave and continuous on `[0, 1]`, `0 < Q ≤ 1`, and
`r` is not of the form `q ↦ r(0) + m q` on `[0, Q]`, then some `q₀ ∈ (0, Q)` has
`r(0) < supportIntercept r q₀`. This is the contrapositive of `affine_of_supportIntercept_le`. -/
theorem exists_supportIntercept_gt (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1))
    {Q : ℝ} (hQ : 0 < Q) (hQ1 : Q ≤ 1) (hnot : ¬ ∃ m, ∀ q ∈ Icc 0 Q, r q = r 0 + m * q) :
    ∃ q₀ ∈ Ioo 0 Q, r 0 < supportIntercept r q₀ := by
  by_contra h
  push Not at h
  exact hnot (affine_of_supportIntercept_le hr hc hQ hQ1 h)

/-- **A raised supporting line beats a selling price.** If `r` is concave on `[0, 1]`,
`q₀ ∈ (0, 1)`, `q₀ < Q ≤ 1`, `β Q ≤ r(Q)` and `0 < supportIntercept r q₀`, then
`β < r(q₀)/q₀`. The inequality is strict; with intercept `0` equality can occur. -/
theorem lt_price_of_supportIntercept_pos (hr : ConcaveOn ℝ (Icc 0 1) r) {q₀ Q β : ℝ}
    (hq₀ : q₀ ∈ Ioo (0 : ℝ) 1) (hlt : q₀ < Q) (hQ1 : Q ≤ 1) (hsell : β * Q ≤ r Q)
    (hpos : 0 < supportIntercept r q₀) : β < r q₀ / q₀ := by
  have hs := le_support hr hq₀ (⟨hq₀.1.le.trans hlt.le, hQ1⟩ : Q ∈ Icc (0 : ℝ) 1)
  simp only [supportIntercept] at hpos
  set m := rightSlope r q₀
  have hQ0 : 0 < Q := hq₀.1.trans hlt
  rw [lt_div_iff₀ hq₀.1]
  -- `β Q ≤ r q₀ + m (Q - q₀)` and `r q₀ > m q₀`
  by_contra hge
  push Not at hge
  have h1 : β * Q ≤ r q₀ + m * (Q - q₀) := hsell.trans hs
  -- multiply `r q₀ ≤ β q₀` by `Q - q₀ > 0` and combine
  have h2 : r q₀ * Q ≤ β * q₀ * Q := mul_le_mul_of_nonneg_right hge hQ0.le
  nlinarith [mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hpos), hq₀.1]

private lemma r_one {a : ℝ} (h : LShape r a)
    : r 1 = 0 := by rw [h.lin 1 ⟨h.lt_one.le, le_rfl⟩]; ring

/-- On the linear part the supporting line passes through `(1, 0)`. -/
private lemma support_one {a : ℝ} (h : LShape r a) {q : ℝ} (hq : q ∈ Ioo a 1) :
    r q + rightSlope r q * (1 - q) = 0 := by
  have hlin : ∀ x ∈ Icc a 1, r x = r a / (1 - a) - r a / (1 - a) * x := fun x hx => by
    rw [h.lin x hx]; ring
  have hd : HasDerivWithinAt r (-(r a / (1 - a))) (Ioi q) q := by
    have h0 : HasDerivWithinAt (fun x => r a / (1 - a) - r a / (1 - a) * x) (-(r a / (1 - a)))
        (Ioi q) q := by
      have := ((hasDerivWithinAt_id q (Ioi q)).const_mul (r a / (1 - a))).const_sub (r a / (1 - a))
      simpa using this
    refine h0.congr_of_eventuallyEq ?_ (hlin q ⟨hq.1.le, hq.2.le⟩)
    filter_upwards [Ioo_mem_nhdsGT hq.2] with x hx
    exact hlin x ⟨(hq.1.trans hx.1).le, hx.2.le⟩
  rw [hd.derivWithin (uniqueDiffWithinAt_Ioi q) |> fun e => show rightSlope r q = _ from e,
    hlin q ⟨hq.1.le, hq.2.le⟩]
  ring

/-- `interceptHull r c ≤ r + (c - r(0))` on `[0, 1]` for `c > r(0)`. -/
private theorem hull_le_add {a c : ℝ} (h : LShape r a) (hcr : r 0 < c)
    {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    interceptHull r c q ≤ r q + (c - r 0) := by
  rcases eq_or_lt_of_le hq.1 with hq0 | hq0
  · rw [← hq0, interceptHull_zero h.cont hcr]; linarith
  rcases eq_or_lt_of_le hq.2 with hq1 | hq1
  · -- at `q = 1`, shift the supporting line at a point of the linear part
    subst hq1
    set q' := (a + 1) / 2
    have hq' : q' ∈ Ioo a 1 := ⟨by simp only [q']; linarith [h.lt_one],
      by simp only [q']; linarith [h.lt_one]⟩
    have hq'I : q' ∈ Ioo (0 : ℝ) 1 := ⟨h.pos.trans hq'.1, hq'.2⟩
    have hmaj : (rightSlope r q', supportIntercept r q' + (c - r 0)) ∈ interceptMajorants r c :=
      ⟨by linarith [le_supportIntercept h.concave hq'I], fun y hy => by
        have := le_support h.concave hq'I hy
        simp only [supportIntercept]; linarith⟩
    have := interceptHull_le_line hq hmaj
    have h1 := support_one h hq'
    simp only [supportIntercept] at this
    rw [r_one h]
    linarith
  · have hqI : q ∈ Ioo (0 : ℝ) 1 := ⟨hq0, hq1⟩
    have hmaj : (rightSlope r q, supportIntercept r q + (c - r 0)) ∈ interceptMajorants r c :=
      ⟨by linarith [le_supportIntercept h.concave hqI], fun y hy => by
        have := le_support h.concave hqI hy
        simp only [supportIntercept]; linarith⟩
    have := interceptHull_le_line hq hmaj
    simp only [supportIntercept] at this
    linarith

/-- **Locality of the raise.** If `supportIntercept r q₀ ≥ c` for some `q₀ ∈ (0, 1)`, the hull
agrees with `r` on `[q₀, 1]`. -/
private theorem hull_eq_of_intercept_le {a c : ℝ} (h : LShape r a)
    {q₀ : ℝ} (hq₀ : q₀ ∈ Ioo (0 : ℝ) 1)
    (hint : c ≤ supportIntercept r q₀) {q : ℝ} (hq : q ∈ Icc q₀ 1) : interceptHull r c q = r q := by
  have hqI : q ∈ Icc (0 : ℝ) 1 := ⟨hq₀.1.le.trans hq.1, hq.2⟩
  refine le_antisymm ?_ (le_interceptHull h.cont hqI)
  rcases eq_or_lt_of_le hq.2 with hq1 | hq1
  · subst hq1
    set q' := max q₀ ((a + 1) / 2)
    have hq'1 : q' < 1 := max_lt hq₀.2 (by linarith [h.lt_one])
    have hq'a : a < q' := lt_of_lt_of_le (by linarith [h.lt_one]) (le_max_right _ _)
    have hq'I : q' ∈ Ioo (0 : ℝ) 1 := ⟨h.pos.trans hq'a, hq'1⟩
    have hmaj := support_mem_interceptMajorants h.concave hq'I
      (hint.trans (supportIntercept_mono h.concave hq₀ hq'I (le_max_left _ _)))
    have := interceptHull_le_line hqI hmaj
    have h1 := support_one h ⟨hq'a, hq'1⟩
    simp only [supportIntercept] at this
    rw [r_one h]
    linarith
  · have hqI' : q ∈ Ioo (0 : ℝ) 1 := ⟨hq₀.1.trans_le hq.1, hq1⟩
    have hmaj := support_mem_interceptMajorants h.concave hqI'
      (hint.trans (supportIntercept_mono h.concave hq₀ hqI' hq.1))
    have := interceptHull_le_line hqI hmaj
    simp only [supportIntercept] at this
    linarith

private lemma continuousOn_hull {a c q₀ : ℝ} (h : LShape r a) (hq₀ : q₀ ∈ Ioo (0 : ℝ) 1)
    (hcr : r 0 < c)
    (hint : c ≤ supportIntercept r q₀) : ContinuousOn (interceptHull r c) (Icc 0 1) := by
  have hcv : ConcaveOn ℝ (Icc 0 1) (interceptHull r c) := concaveOn_interceptHull h.cont
  refine hcv.continuousOn_Icc ?_ ?_
  · -- at `0`: squeeze between the chord to `1` and `r + (c - r 0)`
    have hlow : ∀ q ∈ Icc (0 : ℝ) 1,
        (1 - q) * c + q * interceptHull r c 1 ≤ interceptHull r c q := by
      intro q hq
      have := hcv.2 (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)
        (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1) (sub_nonneg.mpr hq.2) hq.1 (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, mul_one, interceptHull_zero h.cont hcr] at this
      exact this
    have hup : ∀ q ∈ Icc (0 : ℝ) 1, interceptHull r c q ≤ r q + (c - r 0) := fun q hq =>
      hull_le_add h hcr hq
    rw [ContinuousWithinAt, interceptHull_zero h.cont hcr]
    have hcont0 : ContinuousWithinAt r (Icc 0 1) 0 := h.cont 0 ⟨le_rfl, zero_le_one⟩
    have hIcc : 𝓝[Icc (0 : ℝ) 1] 0 = 𝓝[Ici 0] 0 := by
      rw [nhdsWithin_Icc_eq_nhdsGE zero_lt_one]
    have hup' : Tendsto (fun q => r q + (c - r 0)) (𝓝[Ici 0] 0) (𝓝 c) := by
      rw [← hIcc]
      have := hcont0.tendsto.add_const (c - r 0)
      simpa using this
    have hlow' :
        Tendsto (fun q : ℝ => (1 - q) * c + q * interceptHull r c 1) (𝓝[Ici 0] 0) (𝓝 c) := by
      have : Tendsto (fun q : ℝ => (1 - q) * c + q * interceptHull r c 1) (𝓝 0)
          (𝓝 ((1 - 0) * c + 0 * interceptHull r c 1)) := by
        exact ((tendsto_const_nhds.sub tendsto_id).mul tendsto_const_nhds).add
          (tendsto_id.mul tendsto_const_nhds)
      simpa using this.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ q in 𝓝[Ici 0] (0 : ℝ), q ∈ Icc (0 : ℝ) 1 := by
      rw [← hIcc]; exact self_mem_nhdsWithin
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow' hup'
      (hev.mono fun q hq => hlow q hq) (hev.mono fun q hq => hup q hq)
  · -- at `1`: the hull is `r` on `[q₀, 1]`
    have hcont1 : ContinuousWithinAt r (Iic 1) 1 := by
      have := h.cont 1 ⟨zero_le_one, le_rfl⟩
      rw [ContinuousWithinAt] at this ⊢
      rwa [nhdsWithin_Icc_eq_nhdsLE zero_lt_one] at this
    refine hcont1.congr_of_eventuallyEq ?_ (hull_eq_of_intercept_le h hq₀ hint ⟨hq₀.2.le, le_rfl⟩)
    filter_upwards [Ioc_mem_nhdsLE hq₀.2] with q hq
    exact hull_eq_of_intercept_le h hq₀ hint ⟨hq.1.le, hq.2⟩

/-- On the linear part (from `a` on) the supporting-line intercept is `r(a)/(1-a)`. -/
private lemma supportIntercept_linear {a : ℝ} (h : LShape r a) {q : ℝ} (hq : q ∈ Ico a 1) :
    supportIntercept r q = r a / (1 - a) := by
  have h1a : 0 < 1 - a := by linarith [h.lt_one]
  have hlin : ∀ x ∈ Icc a 1, r x = r a / (1 - a) - r a / (1 - a) * x := fun x hx => by
    rw [h.lin x hx]; field_simp
  have hd : HasDerivWithinAt r (-(r a / (1 - a))) (Ioi q) q := by
    have h0 : HasDerivWithinAt (fun x => r a / (1 - a) - r a / (1 - a) * x) (-(r a / (1 - a)))
        (Ioi q) q := by
      have := ((hasDerivWithinAt_id q (Ioi q)).const_mul (r a / (1 - a))).const_sub (r a / (1 - a))
      simpa using this
    refine h0.congr_of_eventuallyEq ?_ (hlin q ⟨hq.1, hq.2.le⟩)
    filter_upwards [Ioo_mem_nhdsGT hq.2] with x hx
    exact hlin x ⟨hq.1.trans hx.1.le, hx.2.le⟩
  have hs : rightSlope r q = -(r a / (1 - a)) := hd.derivWithin (uniqueDiffWithinAt_Ioi q)
  simp only [supportIntercept, hs, hlin q ⟨hq.1, hq.2.le⟩]
  ring

/-- **The raise keeps the Lemma 2 shape.** For `r(0) < c ≤ min (supportIntercept r q₀) (r a)`
the raised curve `interceptHull r c` is Lemma-2-shaped with the same monopoly quantile `a`. -/
private theorem lemma2Shape_hull {a c q₀ : ℝ} (h : LShape r a) (hq₀ : q₀ ∈ Ioo (0 : ℝ) 1)
    (hcr : r 0 < c)
    (hint : c ≤ supportIntercept r q₀) (hca : c ≤ r a) : LShape (interceptHull r c) a := by
  have hcv : ConcaveOn ℝ (Icc 0 1) (interceptHull r c) := concaveOn_interceptHull h.cont
  -- the hull agrees with `r` on `[min q₀ a, 1]`
  set q₁ := min q₀ a
  have hq₁ : q₁ ∈ Ioo (0 : ℝ) 1 := ⟨lt_min hq₀.1 h.pos, (min_le_right _ _).trans_lt h.lt_one⟩
  have hint₁ : c ≤ supportIntercept r q₁ := by
    rcases le_total q₀ a with hqa | hqa
    · rw [show q₁ = q₀ from min_eq_left hqa]; exact hint
    · rw [show q₁ = a from min_eq_right hqa, supportIntercept_linear h ⟨le_rfl, h.lt_one⟩,
        ← supportIntercept_linear h ⟨hqa, hq₀.2⟩]
      exact hint
  have heq : ∀ q ∈ Icc q₁ 1, interceptHull r c q = r q := fun q hq =>
    hull_eq_of_intercept_le h hq₁ hint₁ hq
  have hqa : q₁ ≤ a := min_le_right _ _
  have ha : interceptHull r c a = r a := heq a ⟨hqa, h.lt_one.le⟩
  refine ⟨hcv, continuousOn_hull h hq₁ hcr hint₁, ?_, h.pos, h.lt_one, ?_, ?_⟩
  · rw [interceptHull_zero h.cont hcr]; linarith [h.zero_nonneg]
  · -- `r a` is the maximum of `r`, so the horizontal line at `r a` is a majorant
    have hra0 : 0 ≤ r a :=
      h.zero_nonneg.trans (h.mono ⟨le_rfl, h.pos.le⟩ ⟨h.pos.le, le_rfl⟩ h.pos.le)
    have hmaj : ((0 : ℝ), r a) ∈ interceptMajorants r c := by
      refine ⟨hca, fun x hx => ?_⟩
      simp only [zero_mul, zero_add]
      rcases le_total x a with hxa | hxa
      · exact h.mono ⟨hx.1, hxa⟩ ⟨h.pos.le, le_rfl⟩ hxa
      · rw [h.lin x ⟨hxa, hx.2⟩]
        have h1a : 0 < 1 - a := by linarith [h.lt_one]
        rw [mul_div_assoc]
        exact mul_le_of_le_one_right hra0 (by rw [div_le_one h1a]; linarith [hx.2])
    have hle_a : ∀ x ∈ Icc (0 : ℝ) 1, interceptHull r c x ≤ interceptHull r c a := fun x hx => by
      have := interceptHull_le_line hx hmaj
      simp only [zero_mul, zero_add] at this; rw [ha]; exact this
    have hI : ∀ {x}, x ∈ Icc (0 : ℝ) a → x ∈ Icc (0 : ℝ) 1 := fun hx =>
      ⟨hx.1, hx.2.trans h.lt_one.le⟩
    intro x hx y hy hxy
    have hmin := hcv.ge_on_segment (hI hx) (⟨h.pos.le, h.lt_one.le⟩ : a ∈ Icc (0 : ℝ) 1)
      (by rw [segment_eq_Icc (hxy.trans hy.2)]; exact ⟨hxy, hy.2⟩)
    exact (le_min le_rfl (hle_a x (hI hx))).trans hmin
  · intro q hq
    rw [heq q ⟨hqa.trans hq.1, hq.2⟩, ha]
    exact h.lin q hq


/-! ## Statements for curves with the Lemma 2 shape -/

section Public

variable {a q₀ : ℝ} (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1))
  (h0 : 0 ≤ r 0) (ha0 : 0 < a) (ha1 : a < 1) (hmono : MonotoneOn r (Icc 0 a))
  (hlin : ∀ q ∈ Icc a 1, r q = r a * (1 - q) / (1 - a))
include hr hc h0 ha0 ha1 hmono hlin

/-- **The raise exceeds `r` by at most the raise of the intercept.** Let `r` be concave and
continuous on `[0, 1]` with `r(0) ≥ 0`, knot `a ∈ (0, 1)`, nondecreasing on `[0, a]`, and
`r(q) = r(a) (1 - q)/(1 - a)` on `[a, 1]`. If `r(0) < c`, then
`interceptHull r c q ≤ r(q) + (c - r(0))` for every `q ∈ [0, 1]`, endpoints included.

The proof shifts the supporting line at `q` (at `q = 0` it uses `interceptHull r c 0 = c`, at
`q = 1` a supporting line on the affine tail).

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, §4.3, Case I.1 (first bullet), where the
intercept is raised by `Δ = c - r(0)`; this bound is a supporting fact of this library. -/
theorem interceptHull_le_add (hcr : r 0 < c) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    interceptHull r c q ≤ r q + (c - r 0) :=
  hull_le_add ⟨hr, hc, h0, ha0, ha1, hmono, hlin⟩ hcr hq

/-- **The raise does not change the curve beyond a supporting point.** Let `r` be concave and
continuous on `[0, 1]` with `r(0) ≥ 0`, knot `a ∈ (0, 1)`, nondecreasing on `[0, a]`, and
`r(q) = r(a) (1 - q)/(1 - a)` on `[a, 1]`. If `q₀ ∈ (0, 1)` and `c ≤ supportIntercept r q₀`, then
`interceptHull r c q = r(q)` for every `q ∈ [q₀, 1]`.

No lower bound on `c` is needed. The interval need not be the largest one on which the hull
equals `r`.

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, §4.3, Case I.1 (first bullet; Figure
6(a)), where the raised curve keeps the original curve beyond the tangent point; here the tangent
point is replaced by the threshold `c ≤ supportIntercept r q₀`. -/
theorem interceptHull_eq_of_le_supportIntercept (hq₀ : q₀ ∈ Ioo (0 : ℝ) 1)
    (hint : c ≤ supportIntercept r q₀) {q : ℝ} (hq : q ∈ Icc q₀ 1) : interceptHull r c q = r q :=
  hull_eq_of_intercept_le ⟨hr, hc, h0, ha0, ha1, hmono, hlin⟩ hq₀ hint hq

/-- **The raise is continuous.** Let `r` be concave and continuous on `[0, 1]` with `r(0) ≥ 0`,
knot `a ∈ (0, 1)`, nondecreasing on `[0, a]`, and `r(q) = r(a) (1 - q)/(1 - a)` on `[a, 1]`. If
`q₀ ∈ (0, 1)` and `r(0) < c ≤ supportIntercept r q₀`, then `interceptHull r c` is continuous on
the closed interval `[0, 1]`.

Concavity gives continuity on `(0, 1)`. At `0` the hull is squeezed between a chord and
`r + (c - r(0))`; at `1` it agrees with `r` near `1`.

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, §4.3, Case I.1 (first bullet), the
context of the raise; this continuity statement is a supporting fact of this library. -/
theorem continuousOn_interceptHull (hq₀ : q₀ ∈ Ioo (0 : ℝ) 1) (hcr : r 0 < c)
    (hint : c ≤ supportIntercept r q₀) : ContinuousOn (interceptHull r c) (Icc 0 1) :=
  continuousOn_hull ⟨hr, hc, h0, ha0, ha1, hmono, hlin⟩ hq₀ hcr hint

/-- **The intercept on the affine tail.** Let `r` be concave and continuous on `[0, 1]` with
`r(0) ≥ 0`, knot `a ∈ (0, 1)`, nondecreasing on `[0, a]`, and `r(q) = r(a) (1 - q)/(1 - a)` on
`[a, 1]`. For `q ∈ [a, 1)`, `supportIntercept r q = r(a)/(1 - a)`: the tangent line there is the
tail line through `(a, r(a))` and `(1, 0)`. The value at `q = 1` is not covered (the right
derivative is taken within `(1, ∞)`).

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, Lemma 2 (the affine tail). -/
theorem supportIntercept_eq_of_linear {q : ℝ} (hq : q ∈ Ico a 1) :
    supportIntercept r q = r a / (1 - a) :=
  supportIntercept_linear ⟨hr, hc, h0, ha0, ha1, hmono, hlin⟩ hq

/-- **The raise keeps the Lemma 2 shape.** Let `r` be concave and continuous on `[0, 1]` with
`r(0) ≥ 0`, knot `a ∈ (0, 1)`, nondecreasing on `[0, a]`, and `r(q) = r(a) (1 - q)/(1 - a)` on
`[a, 1]`. If `q₀ ∈ (0, 1)`, `r(0) < c ≤ supportIntercept r q₀` and `c ≤ r(a)`, then
`g = interceptHull r c` satisfies the same hypotheses with the same knot `a`:
- `g` is concave and continuous on `[0, 1]`;
- `g(0) ≥ 0`;
- `g` is nondecreasing on `[0, a]`;
- `g(q) = g(a) (1 - q)/(1 - a)` on `[a, 1]`.

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, Lemma 2 (the shape) and §4.3, Case I.1
(first bullet, the raise). -/
theorem interceptHull_shape (hq₀ : q₀ ∈ Ioo (0 : ℝ) 1) (hcr : r 0 < c)
    (hint : c ≤ supportIntercept r q₀) (hca : c ≤ r a) :
    ConcaveOn ℝ (Icc 0 1) (interceptHull r c) ∧ ContinuousOn (interceptHull r c) (Icc 0 1) ∧
      0 ≤ interceptHull r c 0 ∧ MonotoneOn (interceptHull r c) (Icc 0 a) ∧
      ∀ q ∈ Icc a 1, interceptHull r c q = interceptHull r c a * (1 - q) / (1 - a) := by
  have h := lemma2Shape_hull ⟨hr, hc, h0, ha0, ha1, hmono, hlin⟩ hq₀ hcr hint hca
  exact ⟨h.concave, h.cont, h.zero_nonneg, h.mono, h.lin⟩

end Public

end MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw
