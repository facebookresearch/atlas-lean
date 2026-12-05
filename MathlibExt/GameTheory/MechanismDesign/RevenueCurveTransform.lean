/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

/-! # Tailoring and chopping a concave revenue curve

Two edits of a revenue-quantile curve `r` on `[0, 1]`, and what they do to the laws of
`RevenueCurveLaw`. Throughout, `r` is concave on `[0, 1]` and `r(1) ≥ 0`; the cut point `a`
satisfies `0 ≤ a < 1`.

* **Tailoring.** `tailor r a q = min (r q) (r(a)(1 - q)/(1 - a))` equals `r` on `[0, a]` and the
  chord from `(a, r(a))` to `(1, 0)` on `[a, 1]`. It is concave, continuous when `r` is, keeps
  `r(0)` and lies below `r`. With `r(0) ≥ 0`, the supremum of the selling quantiles does not
  increase at any price (`tailor_sellQuantile_le`); it need not be attained. For `r` continuous
  on `[0, 1]`, `valueLaw_real_Ici` identifies these suprema with sale probabilities. Independently
  of continuity, if `r(0) ≥ 0` and `∂₊r ≤ κ` on `[a, 1)` for some `κ ≥ 0`,
  then `Pr[∂₊r(U) ≥ x]` is unchanged for every `x > κ` (`virtualLaw_tailor_real_Ici`).
* **Chopping.** If `r` is also nondecreasing on `[0, a]`, then `chop r a` equals `r - r(0)` on
  `[0, a]` and the line from `(a, r(a) - r(0))` to `(1, 0)` on `[a, 1]`. It is concave, continuous
  when `r` is, and has `chop r a 0 = 0`. If `∂₊r ≤ κ` on `[a, 1)` for some `κ ≥ 0`, then
  `Pr[∂₊r(U) ≥ x]` is unchanged for every `x > κ` (`virtualQuantile_chop`). `addTail s c` adds the
  line `c (1 - q)` to a curve `s`, and moving `r(0)` from `r` to `s` keeps the sum of the values
  at `0` (`chop_zero_add_addTail_zero`).

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, "Tight approximation ratio of anonymous
pricing", STOC 2019, arXiv:1811.00763. The proof of Lemma 2 there (§4.1) tailors each curve at
the least quantile up to its monopoly quantile where `∂₊r ≤ 1`, and compares the virtual-value
laws above `1`; that is `κ = 1` here. The proof of Lemma 6 (Appendix C.1) chops buyer `k` at its
monopoly quantile and adds `r_k(0)(1 - q)` to the extra buyer's curve, which is `addTail`. Only
these curve-level facts are proved here; the anonymous-pricing feasibility of the chop and the
optimal-revenue identities of those proofs are not. -/

open MeasureTheory Set Filter Topology

namespace MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

variable {r : ℝ → ℝ} {a : ℝ}

/-- A concave curve on `[0, 1]` with nonnegative endpoints is nonnegative. -/
private lemma nonneg_of_concave (hr : ConcaveOn ℝ (Icc 0 1) r) (h0 : 0 ≤ r 0) (h1 : 0 ≤ r 1)
    {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) : 0 ≤ r q := by
  have := hr.2 (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)
    (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1) (by linarith [hq.2] : (0 : ℝ) ≤ 1 - q) hq.1
    (by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at this
  nlinarith [mul_nonneg (by linarith [hq.2] : (0 : ℝ) ≤ 1 - q) h0, mul_nonneg hq.1 h1]

/-- The affine function `q ↦ r(a)(1 - q)/(1 - a)`. For `a ≠ 1` it takes the values `r(a)` at
`a` and `0` at `1`; for `a = 1` it is identically zero. -/
noncomputable def chord (r : ℝ → ℝ) (a q : ℝ) : ℝ := r a * (1 - q) / (1 - a)

/-- Tailoring at `a`: the pointwise minimum of `r(q)` and `r(a)(1 - q)/(1 - a)`. For a
concave `r` with `r(1) ≥ 0` and `0 ≤ a < 1` this is `r` on `[0, a]` and the chord on `[a, 1]`
(`tailor_eq_of_le`, `tailor_eq_of_ge`). It is the edit in the proof of Lemma 2 of Jin, Lu, Qi,
Tang and Xiao, arXiv:1811.00763. -/
noncomputable def tailor (r : ℝ → ℝ) (a q : ℝ) : ℝ := min (r q) (chord r a q)

/-- For `0 ≤ x ≤ z ≤ 1` with `x < 1`, concavity gives `r(z) ≥ ((1-z) r(x) + (z-x) r(1))/(1-x)`. -/
private lemma concave_between_one (hr : ConcaveOn ℝ (Icc 0 1) r) {x z : ℝ} (hx : 0 ≤ x)
    (hxz : x ≤ z) (hz : z ≤ 1) (hx1 : x < 1) : ((1 - z) * r x + (z - x) * r 1) / (1 - x) ≤ r z := by
  have h1x : 0 < 1 - x := by linarith
  set t := (z - x) / (1 - x)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) h1x.le
  have ht1 : 1 - t = (1 - z) / (1 - x) := by simp only [t]; field_simp; ring
  have h1t : (0 : ℝ) ≤ 1 - t := by rw [ht1]; exact div_nonneg (by linarith) h1x.le
  have := hr.2 (⟨hx, hx1.le⟩ : x ∈ Icc (0 : ℝ) 1) (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1)
    h1t ht0 (by ring)
  have hpt : (1 - t) • x + t • (1 : ℝ) = z := by
    simp only [smul_eq_mul, mul_one, t]; field_simp; ring
  rw [hpt] at this
  simp only [smul_eq_mul, ht1] at this
  calc ((1 - z) * r x + (z - x) * r 1) / (1 - x)
      = (1 - z) / (1 - x) * r x + (z - x) / (1 - x) * r 1 := by field_simp
    _ ≤ r z := this

/-- For a concave `r` with `r(1) ≥ 0` and `a < 1`, the curve lies below its chord from
`(a, r(a))` to `(1, 0)` at every `q ∈ [0, a]`. -/
lemma le_chord (hr : ConcaveOn ℝ (Icc 0 1) r) (h1 : 0 ≤ r 1) (ha1 : a < 1) {q : ℝ} (hq0 : 0 ≤ q)
    (hqa : q ≤ a) : r q ≤ chord r a q := by
  have h1q : 0 < 1 - q := by linarith
  have h1a : 0 < 1 - a := by linarith
  have := concave_between_one hr hq0 hqa ha1.le (lt_of_le_of_lt hqa ha1)
  rw [div_le_iff₀ h1q] at this
  unfold chord
  rw [le_div_iff₀ h1a]
  nlinarith [mul_nonneg (sub_nonneg.mpr hqa) h1]

/-- For a concave `r` with `r(1) ≥ 0` and `0 ≤ a < 1`, the chord from `(a, r(a))` to `(1, 0)`
lies below the curve at every `q ∈ [a, 1]`. -/
lemma chord_le (hr : ConcaveOn ℝ (Icc 0 1) r) (h1 : 0 ≤ r 1) (ha0 : 0 ≤ a) (ha1 : a < 1) {q : ℝ}
    (haq : a ≤ q) (hq1 : q ≤ 1) : chord r a q ≤ r q := by
  have h1a : 0 < 1 - a := by linarith
  have := concave_between_one hr ha0 haq hq1 ha1
  unfold chord
  calc r a * (1 - q) / (1 - a) ≤ ((1 - q) * r a + (q - a) * r 1) / (1 - a) := by
        apply div_le_div_of_nonneg_right _ h1a.le
        nlinarith [mul_nonneg (sub_nonneg.mpr haq) h1]
    _ ≤ r q := this

/-- For a concave `r` with `r(1) ≥ 0` and `a < 1`, tailoring at `a` keeps `r` on `[0, a]`. -/
lemma tailor_eq_of_le (hr : ConcaveOn ℝ (Icc 0 1) r) (h1 : 0 ≤ r 1) (ha1 : a < 1) {q : ℝ}
    (hq0 : 0 ≤ q) (hqa : q ≤ a) : tailor r a q = r q :=
  min_eq_left (le_chord hr h1 ha1 hq0 hqa)

/-- For a concave `r` with `r(1) ≥ 0` and `0 ≤ a < 1`, tailoring at `a` is the chord on
`[a, 1]`. -/
lemma tailor_eq_of_ge (hr : ConcaveOn ℝ (Icc 0 1) r) (h1 : 0 ≤ r 1) (ha0 : 0 ≤ a) (ha1 : a < 1)
    {q : ℝ} (haq : a ≤ q) (hq1 : q ≤ 1) : tailor r a q = chord r a q :=
  min_eq_right (chord_le hr h1 ha0 ha1 haq hq1)

/-- Tailoring never raises the curve. -/
lemma tailor_le (q : ℝ) : tailor r a q ≤ r q := min_le_left _ _

/-- For a concave `r` with `r(1) ≥ 0` and `0 ≤ a < 1`, tailoring keeps `r(0)`. -/
lemma tailor_zero (hr : ConcaveOn ℝ (Icc 0 1) r) (h1 : 0 ≤ r 1) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    tailor r a 0 = r 0 :=
  tailor_eq_of_le hr h1 ha1 le_rfl ha0

/-- For a concave `r` with `r(1) ≥ 0` and `0 ≤ a < 1`, the tailored curve vanishes at `1`. -/
lemma tailor_one (hr : ConcaveOn ℝ (Icc 0 1) r) (h1 : 0 ≤ r 1) (ha0 : 0 ≤ a) (ha1 : a < 1) :
    tailor r a 1 = 0 := by
  rw [tailor_eq_of_ge hr h1 ha0 ha1 ha1.le le_rfl]; simp [chord]

/-- For every real cut `a`, the affine function `q ↦ r(a)(1 - q)/(1 - a)` is concave on `[0, 1]`.
At `a = 1` it is the zero function. -/
lemma concaveOn_chord (a : ℝ) : ConcaveOn ℝ (Icc 0 1) (chord r a) := by
  refine ⟨convex_Icc 0 1, fun x _ y _ s t _ _ hst => le_of_eq ?_⟩
  simp only [chord, smul_eq_mul]
  have : t = 1 - s := by linarith
  subst this
  ring

/-- Tailoring a concave curve gives a concave curve. -/
theorem concaveOn_tailor (hr : ConcaveOn ℝ (Icc 0 1) r) (a : ℝ) :
    ConcaveOn ℝ (Icc 0 1) (tailor r a) :=
  hr.inf (concaveOn_chord a)

/-- Tailoring a continuous curve gives a continuous curve on `[0, 1]`. -/
theorem continuousOn_tailor (hc : ContinuousOn r (Icc 0 1)) (a : ℝ) :
    ContinuousOn (tailor r a) (Icc 0 1) :=
  ContinuousOn.inf hc
    ((continuous_const.mul (continuous_const.sub continuous_id)).div_const _).continuousOn

/-- If `s ≤ r` on `[0, 1]` and `s(0) ≥ 0`, then for every real price `p`, the supremum of the
quantiles `q ∈ [0, 1]` with `p q ≤ s(q)` is at most the supremum for `r`. Neither supremum is
required to be attained. -/
theorem sellQuantile_mono {s : ℝ → ℝ} (h0 : 0 ≤ s 0)
    (hle : ∀ q ∈ Icc (0 : ℝ) 1, s q ≤ r q) (p : ℝ) : sellQuantile s p ≤ sellQuantile r p :=
  csSup_le_csSup (bddAbove_sellSet p) ⟨0, zero_mem_sellSet h0 p⟩
    (fun q hq => ⟨hq.1, le_trans hq.2 (hle q hq.1)⟩)

/-- For a concave `r` on `[0, 1]` with `r(0), r(1) ≥ 0` and `0 ≤ a < 1`, tailoring at `a` does
not raise the supremum of the selling quantiles at any real price. This comparison does not
require a largest selling quantile to exist. -/
theorem tailor_sellQuantile_le (hr : ConcaveOn ℝ (Icc 0 1) r) (h0 : 0 ≤ r 0) (h1 : 0 ≤ r 1)
    (ha0 : 0 ≤ a) (ha1 : a < 1) (p : ℝ) :
    sellQuantile (tailor r a) p ≤ sellQuantile r p :=
  sellQuantile_mono (by rw [tailor_zero hr h1 ha0 ha1]; exact h0) (fun q _ => tailor_le q) p

private lemma rightSlope_eq_of_eventuallyEq {f g : ℝ → ℝ} {u : ℝ} (h : f =ᶠ[𝓝[Ioi u] u] g)
    (hu : f u = g u) : rightSlope f u = rightSlope g u :=
  h.derivWithin_eq hu

/-- For any real `a` and `u`, the right derivative of `q ↦ r(a)(1 - q)/(1 - a)` at `u` is
`-r(a)/(1 - a)`, including the zero slope of the zero function when `a = 1`. -/
lemma rightSlope_chord (u : ℝ) : rightSlope (chord r a) u = -r a / (1 - a) := by
  have h : HasDerivAt (fun q => r a * (1 - q) / (1 - a)) (r a * (-1) / (1 - a)) u :=
    (((hasDerivAt_id' u).const_sub 1).const_mul (r a)).div_const (1 - a)
  have e : -r a / (1 - a) = r a * (-1) / (1 - a) := by ring
  rw [e]
  exact h.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi u)

/-- For a concave `r` with `r(1) ≥ 0` and `a < 1`, tailoring at `a` keeps the right derivative
at every `u ∈ (0, a)`. -/
lemma rightSlope_tailor_of_lt (hr : ConcaveOn ℝ (Icc 0 1) r) (h1 : 0 ≤ r 1) (ha1 : a < 1)
    {u : ℝ} (hu0 : 0 < u) (hua : u < a) : rightSlope (tailor r a) u = rightSlope r u := by
  refine rightSlope_eq_of_eventuallyEq ?_ (tailor_eq_of_le hr h1 ha1 hu0.le hua.le)
  filter_upwards [Ioo_mem_nhdsGT hua] with q hq
  exact tailor_eq_of_le hr h1 ha1 (hu0.le.trans hq.1.le) hq.2.le

/-- For a concave `r` with `r(1) ≥ 0` and `0 ≤ a < 1`, the right derivative of the tailored curve
at every `u ∈ [a, 1)` is the chord slope `-r(a)/(1 - a)`. -/
lemma rightSlope_tailor_of_ge (hr : ConcaveOn ℝ (Icc 0 1) r) (h1 : 0 ≤ r 1) (ha0 : 0 ≤ a)
    (ha1 : a < 1) {u : ℝ} (hau : a ≤ u) (hu1 : u < 1) :
    rightSlope (tailor r a) u = -r a / (1 - a) := by
  rw [← rightSlope_chord (r := r) (a := a) u]
  refine rightSlope_eq_of_eventuallyEq ?_ (tailor_eq_of_ge hr h1 ha0 ha1 hau hu1.le)
  filter_upwards [Ioo_mem_nhdsGT hu1] with q hq
  exact tailor_eq_of_ge hr h1 ha0 ha1 (hau.trans hq.1.le) hq.2.le

/-- For a concave `r` with `r(0), r(1) ≥ 0`, `0 ≤ a < 1`, and `∂₊r ≤ κ` on `[a, 1)` for some
`κ ≥ 0`, tailoring at `a` leaves `virtualQuantile r x` unchanged for every `x > κ`. -/
theorem virtualQuantile_tailor (hr : ConcaveOn ℝ (Icc 0 1) r) (h0 : 0 ≤ r 0) (h1 : 0 ≤ r 1)
    (ha0 : 0 ≤ a) (ha1 : a < 1) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : ∀ u ∈ Ico a 1, rightSlope r u ≤ κ)
    {x : ℝ} (hx : κ < x) : virtualQuantile (tailor r a) x = virtualQuantile r x := by
  have hra : 0 ≤ r a := nonneg_of_concave hr h0 h1 ⟨ha0, ha1.le⟩
  have hset : virtualSet (tailor r a) x = virtualSet r x := by
    ext u
    simp only [virtualSet, mem_ofPred_eq]
    constructor
    · rintro ⟨hu, hxu⟩
      refine ⟨hu, ?_⟩
      rcases lt_or_ge u a with hua | hau
      · rwa [← rightSlope_tailor_of_lt hr h1 ha1 hu.1 hua]
      · rw [rightSlope_tailor_of_ge hr h1 ha0 ha1 hau hu.2] at hxu
        have : -r a / (1 - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
        linarith
    · rintro ⟨hu, hxu⟩
      refine ⟨hu, ?_⟩
      rcases lt_or_ge u a with hua | hau
      · rwa [rightSlope_tailor_of_lt hr h1 ha1 hu.1 hua]
      · linarith [hκ u ⟨hau, hu.2⟩]
  unfold virtualQuantile; rw [hset]

/-- For a concave `r` with `r(0), r(1) ≥ 0`, `0 ≤ a < 1`, and `∂₊r ≤ κ` on `[a, 1)` for some
`κ ≥ 0`, tailoring at `a` leaves `Pr[∂₊r(U) ≥ x]` unchanged for every `x > κ`. With `κ = 1`
this is the identity of virtual-value laws above `1` in the proof of Lemma 2 of Jin, Lu, Qi,
Tang and Xiao, arXiv:1811.00763. -/
theorem virtualLaw_tailor_real_Ici (hr : ConcaveOn ℝ (Icc 0 1) r) (h0 : 0 ≤ r 0) (h1 : 0 ≤ r 1)
    (ha0 : 0 ≤ a) (ha1 : a < 1) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : ∀ u ∈ Ico a 1, rightSlope r u ≤ κ)
    {x : ℝ} (hx : κ < x) :
    (virtualLaw (tailor r a)).real (Ici x) = (virtualLaw r).real (Ici x) := by
  rw [virtualLaw_real_Ici (concaveOn_tailor hr a), virtualLaw_real_Ici hr,
    virtualQuantile_tailor hr h0 h1 ha0 ha1 hκ0 hκ hx]

/-! ## Chopping the value at `0` -/

/-- Hold `r` constant after `a`: `q ↦ r (min q a)`. -/
noncomputable def flatAfter (r : ℝ → ℝ) (a q : ℝ) : ℝ := r (min q a)

/-- For `0 ≤ a ≤ 1`, a concave `r` that is nondecreasing on `[0, a]` stays concave on `[0, 1]`
when held constant after `a`. -/
lemma concaveOn_flatAfter (hr : ConcaveOn ℝ (Icc 0 1) r) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hmono : MonotoneOn r (Icc 0 a)) : ConcaveOn ℝ (Icc 0 1) (flatAfter r a) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy s t hs ht hst => ?_⟩
  simp only [flatAfter, smul_eq_mul]
  have hxa : min x a ∈ Icc (0 : ℝ) a := ⟨le_min hx.1 ha0, min_le_right _ _⟩
  have hya : min y a ∈ Icc (0 : ℝ) a := ⟨le_min hy.1 ha0, min_le_right _ _⟩
  have hcomb : s * min x a + t * min y a ∈ Icc (0 : ℝ) a := by
    refine ⟨by nlinarith [hxa.1, hya.1], ?_⟩
    nlinarith [hxa.2, hya.2]
  have hle : s * min x a + t * min y a ≤ min (s * x + t * y) a := by
    refine le_min ?_ ?_
    · nlinarith [min_le_left x a, min_le_left y a]
    · exact hcomb.2
  have hmin : min (s * x + t * y) a ∈ Icc (0 : ℝ) a :=
    ⟨le_min (by nlinarith [hx.1, hy.1]) ha0, min_le_right _ _⟩
  have h1 := hmono hcomb hmin hle
  have h2 := hr.2 (⟨hxa.1, hxa.2.trans ha1⟩ : min x a ∈ Icc (0 : ℝ) 1)
    (⟨hya.1, hya.2.trans ha1⟩ : min y a ∈ Icc (0 : ℝ) 1) hs ht hst
  simp only [smul_eq_mul] at h2
  linarith

/-- For `0 ≤ a ≤ 1`, holding a continuous curve constant after `a` gives a continuous curve
on `[0, 1]`. -/
lemma continuousOn_flatAfter (hc : ContinuousOn r (Icc 0 1)) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ContinuousOn (flatAfter r a) (Icc 0 1) :=
  hc.comp (continuous_id.min continuous_const).continuousOn
    (fun _ hq => ⟨le_min hq.1 ha0, (min_le_right _ _).trans ha1⟩)

/-- Chopping at `a`: tailor `r - r(0)`, held constant after `a`, at `a`. For a concave `r` that
is nondecreasing on `[0, a]` with `0 ≤ a < 1` this is `r - r(0)` on `[0, a]` and the line from
`(a, r(a) - r(0))` to `(1, 0)` on `[a, 1]` (`chop_eq_of_le`, `chop_eq_of_ge`). It is the edit of
buyer `k` in the proof of Lemma 6 of Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763. -/
noncomputable def chop (r : ℝ → ℝ) (a : ℝ) : ℝ → ℝ := tailor (fun q => flatAfter r a q - r 0) a

/-- Add the line `c (1 - q)` to a curve `s`. -/
noncomputable def addTail (s : ℝ → ℝ) (c : ℝ) (q : ℝ) : ℝ := s q + c * (1 - q)

private lemma concaveOn_sub_const {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Icc 0 1) f) (c : ℝ) :
    ConcaveOn ℝ (Icc 0 1) (fun q => f q - c) :=
  ⟨convex_Icc 0 1, fun x hx y hy u v hu hv huv => by
    have h := hf.2 hx hy hu hv huv
    have e : u * c + v * c = c := by rw [← add_mul, huv, one_mul]
    simp only [smul_eq_mul] at h ⊢
    linarith⟩

private lemma rightSlope_flatAfter_sub_of_lt {u : ℝ} (hua : u < a) :
    rightSlope (fun q => flatAfter r a q - r 0) u = rightSlope r u := by
  have : rightSlope (fun q => flatAfter r a q - r 0) u = rightSlope (fun q => r q - r 0) u := by
    refine rightSlope_eq_of_eventuallyEq ?_ (by simp [flatAfter, min_eq_left hua.le])
    filter_upwards [Ioo_mem_nhdsGT hua] with q hq
    simp [flatAfter, min_eq_left hq.2.le]
  rw [this]; unfold rightSlope; exact derivWithin_sub_const _

private lemma rightSlope_flatAfter_sub_of_ge {u : ℝ} (hau : a ≤ u) :
    rightSlope (fun q => flatAfter r a q - r 0) u = 0 := by
  have : rightSlope (fun q => flatAfter r a q - r 0) u = rightSlope (fun _ => r a - r 0) u := by
    refine rightSlope_eq_of_eventuallyEq ?_ (by simp [flatAfter, min_eq_right hau])
    filter_upwards [self_mem_nhdsWithin] with q (hq : u < q)
    simp [flatAfter, min_eq_right (hau.trans hq.le)]
  rw [this]
  exact (hasDerivWithinAt_const u _ (r a - r 0)).derivWithin (uniqueDiffWithinAt_Ioi u)

section Chop

variable (hr : ConcaveOn ℝ (Icc 0 1) r) (ha0 : 0 ≤ a) (ha1 : a < 1)
  (hmono : MonotoneOn r (Icc 0 a))
include hr ha0 ha1 hmono

private lemma concaveOn_flatAfter_sub : ConcaveOn ℝ (Icc 0 1) (fun q => flatAfter r a q - r 0) :=
  concaveOn_sub_const (concaveOn_flatAfter hr ha0 ha1.le hmono) _

omit hr in
private lemma flatAfter_sub_one_nonneg : 0 ≤ flatAfter r a 1 - r 0 := by
  simp only [flatAfter, min_eq_right ha1.le]
  linarith [hmono (⟨le_rfl, ha0⟩ : (0 : ℝ) ∈ Icc 0 a) ⟨ha0, le_rfl⟩ ha0]

/-- For a concave `r` that is nondecreasing on `[0, a]` with `0 ≤ a < 1`, the chopped curve is
concave. -/
theorem concaveOn_chop : ConcaveOn ℝ (Icc 0 1) (chop r a) :=
  concaveOn_tailor (concaveOn_flatAfter_sub hr ha0 ha1 hmono) a

/-- For a concave `r` that is nondecreasing on `[0, a]` with `0 ≤ a < 1`, the chopped curve is
`r - r(0)` on `[0, a]`. -/
theorem chop_eq_of_le {q : ℝ} (hq0 : 0 ≤ q) (hqa : q ≤ a) : chop r a q = r q - r 0 := by
  unfold chop
  rw [tailor_eq_of_le (concaveOn_flatAfter_sub hr ha0 ha1 hmono)
    (flatAfter_sub_one_nonneg ha0 ha1 hmono) ha1 hq0 hqa]
  simp [flatAfter, min_eq_left hqa]

/-- For a concave `r` that is nondecreasing on `[0, a]` with `0 ≤ a < 1`, the chopped curve is
the line from `(a, r(a) - r(0))` to `(1, 0)` on `[a, 1]`. -/
theorem chop_eq_of_ge {q : ℝ} (haq : a ≤ q) (hq1 : q ≤ 1) :
    chop r a q = (r a - r 0) * (1 - q) / (1 - a) := by
  unfold chop
  rw [tailor_eq_of_ge (concaveOn_flatAfter_sub hr ha0 ha1 hmono)
    (flatAfter_sub_one_nonneg ha0 ha1 hmono) ha0 ha1 haq hq1]
  simp [chord, flatAfter]

/-- For a concave `r` that is nondecreasing on `[0, a]` with `0 ≤ a < 1`, the chopped curve
vanishes at `0`. -/
theorem chop_zero : chop r a 0 = 0 := by
  rw [chop_eq_of_le hr ha0 ha1 hmono le_rfl ha0]; ring

/-- For a concave `r` that is nondecreasing on `[0, a]` with `0 ≤ a < 1`, chopping `r` and adding
`r(0) (1 - q)` to a curve `s` keeps the sum of the values at `0`. -/
theorem chop_zero_add_addTail_zero (s : ℝ → ℝ) : chop r a 0 + addTail s (r 0) 0 = r 0 + s 0 := by
  rw [chop_zero hr ha0 ha1 hmono]; simp only [addTail]; ring

/-- For a concave `r` that is nondecreasing on `[0, a]` with `0 ≤ a < 1`, and `∂₊r ≤ κ` on
`[a, 1)` for some `κ ≥ 0`, chopping at `a` leaves `virtualQuantile r x` unchanged for every
`x > κ`. -/
theorem virtualQuantile_chop {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : ∀ u ∈ Ico a 1, rightSlope r u ≤ κ)
    {x : ℝ} (hx : κ < x) : virtualQuantile (chop r a) x = virtualQuantile r x := by
  have hf := concaveOn_flatAfter_sub hr ha0 ha1 hmono
  have h1 := flatAfter_sub_one_nonneg ha0 ha1 hmono
  have h := virtualQuantile_tailor hf (by simp [flatAfter, min_eq_left ha0]) h1 ha0 ha1 hκ0
    (fun u hu => by rw [rightSlope_flatAfter_sub_of_ge hu.1]; exact hκ0) hx
  unfold chop
  rw [h]
  unfold virtualQuantile virtualSet
  congr 2
  ext u
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨hu, hxu⟩
    refine ⟨hu, ?_⟩
    rcases lt_or_ge u a with hua | hau
    · rwa [← rightSlope_flatAfter_sub_of_lt hua]
    · rw [rightSlope_flatAfter_sub_of_ge hau] at hxu; linarith
  · rintro ⟨hu, hxu⟩
    refine ⟨hu, ?_⟩
    rcases lt_or_ge u a with hua | hau
    · rwa [rightSlope_flatAfter_sub_of_lt hua]
    · linarith [hκ u ⟨hau, hu.2⟩]

end Chop

/-- For `0 ≤ a ≤ 1`, chopping a continuous curve gives a continuous curve on `[0, 1]`. -/
theorem continuousOn_chop (hc : ContinuousOn r (Icc 0 1)) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ContinuousOn (chop r a) (Icc 0 1) :=
  continuousOn_tailor ((continuousOn_flatAfter hc ha0 ha1).sub continuousOn_const) a

/-- Adding the line `c (1 - q)` to a concave curve gives a concave curve. -/
theorem concaveOn_addTail {s : ℝ → ℝ} (hs : ConcaveOn ℝ (Icc 0 1) s) (c : ℝ) :
    ConcaveOn ℝ (Icc 0 1) (addTail s c) := by
  refine hs.add ⟨convex_Icc 0 1, fun x _ y _ u v _ _ huv => le_of_eq ?_⟩
  simp only [smul_eq_mul]
  have : v = 1 - u := by linarith
  subst this; ring

end MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw
