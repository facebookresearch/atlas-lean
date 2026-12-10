/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.C1Base
public import MathlibExt.GameTheory.MechanismDesign.RightSlopeIntegral
public import MathlibExt.GameTheory.MechanismDesign.VirtualObjectiveMonotone

/-! # Main Lemma 4 at an arbitrary virtual threshold

Main Lemma 4 of Jin, Lu, Qi, Tang and Xiao (arXiv:1811.00763) integrates the virtual tail above a
threshold. For a continuous concave curve `r` on `[0, 1]` and a maximizer `q` of `r(x) - y x`,
`RevenueCurveLaw.add_setIntegral_virtualLaw_real_Ici_eq_sub` gives
`r(0) + ∫_{x > y} Pr[Φ ≥ x] dx = r(q) - y q`. Lemma 21.2 uses it at a threshold `y > 0` and at
`q_y = virtualQuantile r y = Pr[Φ ≥ y]`. What this file adds is that `q_y` is such a maximizer:

* `sub_mul_le_virtualQuantile_real`: for every real `y`, `q_y` maximizes `r(q) - y q` on
  `[0, 1]`. Below `q_y` the right slopes are `≥ y` (passing to the limit at `q_y`); above it they
  are `< y`. On a plateau of slope exactly `y`, `q_y` is the right end and every point of the
  plateau is a maximizer.
* `sub_mul_le_virtualQuantile`: the same for `y > 0`, the form its callers use.
* `integral_virtualTail_threshold`: for `y > 0`, the tail is integrable on `(y, ∞)` and
  `r(0) + ∫_{x > y} Pr[Φ ≥ x] dx = r(q_y) - y q_y`.

The source states Main Lemma 4 for a regular distribution and `p ∈ [0, ∞)`, with the right side
evaluated at `1 - D(p+) = Pr[Φ > p]`, the left end of a plateau of slope `p`; here the right side
is evaluated at `Pr[Φ ≥ y]`, its right end. Both ends maximize `r(q) - y q`, so the values agree.
Endpoint cases are covered: `q_y = 0` (no virtual value reaches `y`; both sides are `r(0)`) and
`q_y = 1`. The truncated forms used by Lemma 21.2 are in `Lemma21Lower`.
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory

namespace MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum

open RevenueCurveLaw

variable {r : ℝ → ℝ}

/-- For `r` concave on `[0, 1]`, any real `y`, and `w ∈ (0, 1)`, `rightSlope (fun q => r q - y *
q) w = rightSlope r w - y`. -/
theorem rightSlope_sub_mul (hr : ConcaveOn ℝ (Icc 0 1) r) (y : ℝ) {w : ℝ}
    (hw : w ∈ Ioo (0 : ℝ) 1) : rightSlope (fun q => r q - y * q) w = rightSlope r w - y := by
  have h1 := SingleItemPricing.hasDerivWithinAt_rightSlope
    (hr.subset Ioc_subset_Icc_self (convex_Ioc 0 1)) hw
  have h2 : HasDerivWithinAt (fun q : ℝ => y * q) y (Ioi w) w := by
    simpa using ((hasDerivAt_id w).const_mul y).hasDerivWithinAt
  exact (h1.sub h2).derivWithin (uniqueDiffWithinAt_Ioi w)

/-- **The virtual quantile maximizes `r(q) - y q`, at every real threshold.** For a continuous
concave `r` on `[0, 1]` and any real `y`, `q_y = virtualQuantile r y` satisfies
`r x - y x ≤ r q_y - y q_y` for every `x ∈ [0, 1]`. Continuity on `[0, 1]` matters at the ends:
a concave curve that jumps down at `0` can fail this when `q_y = 0`. -/
theorem sub_mul_le_virtualQuantile_real (hr : ConcaveOn ℝ (Icc 0 1) r)
    (hc : ContinuousOn r (Icc 0 1)) (y : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    r x - y * x ≤ r (virtualQuantile r y) - y * virtualQuantile r y := by
  set a := virtualQuantile r y with ha
  have ha0 : 0 ≤ a := virtualQuantile_nonneg y
  have ha1 : a ≤ 1 := virtualQuantile_le_one y
  rcases le_or_gt x a with hxa | hax
  · -- below: `r - (y - 1)·id` has right slopes `≥ 1` on `(0, a)`, so `r - y·id` is nondecreasing
    rcases eq_or_lt_of_le ha0 with h0 | h0
    · have hx0 : x = 0 := le_antisymm (h0 ▸ hxa) hx.1
      rw [hx0, ← h0]
    · have hlin : ConcaveOn ℝ (Icc 0 1) (fun q : ℝ => -((y - 1) * q)) :=
        ⟨convex_Icc 0 1, fun x _ z _ a b _ _ _ => by simp only [smul_eq_mul]; apply le_of_eq; ring⟩
      have hf : ConcaveOn ℝ (Icc 0 1) (fun q => r q - (y - 1) * q) :=
        (hr.add hlin).congr fun q _ => by simp [sub_eq_add_neg]
      have hfc : ContinuousOn (fun q => r q - (y - 1) * q) (Icc 0 1) :=
        hc.sub (continuousOn_const.mul continuousOn_id)
      have hm := monotoneOn_sub_id_of_C1 hf hfc ⟨h0, ha1⟩ (fun w hw => by
        have hw' : w ∈ Ioo (0 : ℝ) 1 := ⟨hw.1, hw.2.trans_le ha1⟩
        have : y ≤ rightSlope r w := by
          obtain ⟨w', hw'mem, hww'⟩ := exists_lt_of_lt_csSup (insert_nonempty 0 (virtualSet r y))
            hw.2
          rcases hw'mem with rfl | hw''
          · exact absurd hww' (not_lt.2 hw.1.le)
          · exact hw''.2.trans (antitoneOn_rightSlope hr hw' hw''.1 hww'.le)
        rw [rightSlope_sub_mul hr (y - 1) hw']
        linarith) ⟨hx.1, hxa⟩ ⟨ha0, le_rfl⟩ hxa
      simp only at hm
      linarith
  · -- above: slopes are `< y`; pass to the limit at `a`
    have hbound : ∀ w ∈ Ioo a x, r x - y * x ≤ r w - y * w := by
      intro w hw
      have hw01 : w ∈ Ioo (0 : ℝ) 1 := ⟨ha0.trans_lt hw.1, hw.2.trans_le hx.2⟩
      have hlt : rightSlope r w < y := by
        by_contra hge
        push Not at hge
        have : w ≤ a := le_csSup (bddAbove_insert_virtualSet y) (mem_insert_of_mem _ ⟨hw01, hge⟩)
        linarith [hw.1]
      have hs := hr.slope_le_of_hasDerivWithinAt_Ioi ⟨hw01.1.le, hw01.2.le⟩ hx hw.2
        (SingleItemPricing.hasDerivWithinAt_rightSlope
          (hr.subset Ioc_subset_Icc_self (convex_Ioc 0 1)) hw01)
      rw [slope_def_field, div_le_iff₀ (by linarith [hw.2])] at hs
      have : rightSlope r w * (x - w) ≤ y * (x - w) :=
        mul_le_mul_of_nonneg_right hlt.le (by linarith [hw.2])
      linarith
    have hcont : ContinuousWithinAt (fun w => r w - y * w) (Ioo a x) a :=
      ((hc a ⟨ha0, ha1⟩).sub (continuousWithinAt_const.mul continuousWithinAt_id)).mono
        fun w hw => ⟨ha0.trans hw.1.le, hw.2.le.trans hx.2⟩
    have : (𝓝[Ioo a x] a).NeBot := left_nhdsWithin_Ioo_neBot hax
    exact ge_of_tendsto hcont (by filter_upwards [self_mem_nhdsWithin] with w hw using hbound w hw)

/-- **The virtual quantile maximizes `r(q) - y q` at a positive threshold.** For `r` concave and
continuous on `[0, 1]`, `y > 0`, and `x ∈ [0, 1]`, `r x - y * x ≤ r (virtualQuantile r y) - y *
virtualQuantile r y`. -/
theorem sub_mul_le_virtualQuantile (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1))
    {y : ℝ} (_hy : 0 < y) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    r x - y * x ≤ r (virtualQuantile r y) - y * virtualQuantile r y :=
  sub_mul_le_virtualQuantile_real hr hc y hx

/-- **Main Lemma 4 at a virtual threshold `y > 0`.** For `r` concave and continuous on `[0, 1]`
and `y > 0`, let `Φ` have law `virtualLaw r` and put `q_y = virtualQuantile r y`. Then `x ↦
(virtualLaw r).real (Ici x)` is integrable on `(y, ∞)` and `r(0) + ∫ x in Ioi y, (virtualLaw
r).real (Ici x) = r(q_y) - y * q_y`.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, Proc. 51st STOC (2019), pp. 674–685;
arXiv:1811.00763v1, §5 (Main Lemma 4 evaluates the right side at the right limit of the CDF;
this derived version evaluates at the right end `virtualQuantile r y`). -/
theorem integral_virtualTail_threshold (hr : ConcaveOn ℝ (Icc 0 1) r)
    (hc : ContinuousOn r (Icc 0 1)) {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun x => (virtualLaw r).real (Ici x)) (Ioi y) ∧
      r 0 + ∫ x in Ioi y, (virtualLaw r).real (Ici x) =
        r (virtualQuantile r y) - y * virtualQuantile r y :=
  ⟨(integrableOn_virtualLaw_real_Ici hr hc).mono_set (Ioi_subset_Ioi hy.le),
    add_setIntegral_virtualLaw_real_Ici_eq_sub hr hc
      ⟨virtualQuantile_nonneg y, virtualQuantile_le_one y⟩
      fun _ hx => sub_mul_le_virtualQuantile_real hr hc y hx⟩

end MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum
