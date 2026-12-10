/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.C1Interface

/-! # The base case of the (C1) invariant

`C1Interface` carries constraint (C1) of Program (P1) (Jin, Lu, Qi, Tang and Xiao,
arXiv:1811.00763) through DIMINISH as the derivative-free invariant
`g(p) = (p - 1) s(p)` antitone above the monopoly price, where `s = sellQuantile r`. This file
proves the converse of `one_le_rightSlope_of_antitoneOn`, so that an instance satisfying (C1) in
quantile form starts the induction:

* `monotoneOn_sub_id_of_C1`: `1 ≤ ∂₊r` on `(0, q̄)` makes `r - id` nondecreasing on `[0, q̄]`;
* `antitoneOn_g_of_C1`: with `s(v) = q̄` and `r(q̄) = v q̄`, the invariant `g` is antitone on
  `[v, ∞)`.
-/

@[expose] public section

open Set Filter Topology

namespace MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum

open RevenueCurveLaw

variable {r : ℝ → ℝ}

/-- For a curve `r` with `r(0) ≥ 0` and prices `p ≤ p'`, `sellQuantile r p' ≤ sellQuantile r p`. -/
theorem sellQuantile_antitone (hr0 : 0 ≤ r 0) {p p' : ℝ} (hpp : p ≤ p') :
    sellQuantile r p' ≤ sellQuantile r p :=
  csSup_le_csSup (bddAbove_sellSet p) ⟨0, zero_mem_sellSet hr0 p'⟩ fun _ hq =>
    ⟨hq.1, le_trans (mul_le_mul_of_nonneg_right hpp hq.1.1) hq.2⟩

/-- **(C1) makes `r - id` nondecreasing on `[0, q]`.** Let `r` be concave and continuous on `[0,
1]`, `0 < q ≤ 1`, and `1 ≤ rightSlope r u` for every `u ∈ (0, q)`. Then `x ↦ r x - x` is
monotone on the closed interval `[0, q]`. -/
theorem monotoneOn_sub_id_of_C1 (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1))
    {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) (hC1 : ∀ u ∈ Ioo 0 q, 1 ≤ rightSlope r u) :
    MonotoneOn (fun x => r x - x) (Icc 0 q) := by
  -- on the open part: slope over `[x, y]` is at least the right slope at `y`
  have hopen : ∀ x y, 0 ≤ x → x < y → y < q → r x - x ≤ r y - y := by
    intro x y hx hxy hyq
    have hy : y ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hx hxy, hyq.trans_le hq.2⟩
    have hi : y ∈ interior (Icc (0 : ℝ) 1) := by rw [interior_Icc]; exact hy
    have hl := hr.neg.differentiableWithinAt_Iio_of_mem_interior hi
    have hl' : DifferentiableWithinAt ℝ r (Iio y) y := by simpa using hl.neg
    have h1 := hr.leftDeriv_le_slope ⟨hx, (hxy.trans hy.2).le⟩ ⟨hy.1.le, hy.2.le⟩ hxy hl'
    have h2 := (show rightSlope r y ≤ derivWithin r (Iio y) y from by
      simpa only [rightSlope, derivWithin.neg, neg_le_neg_iff] using
        hr.neg.leftDeriv_le_rightDeriv_of_mem_interior hi)
    have h3 := hC1 y ⟨hy.1, hyq⟩
    have hs : 1 ≤ slope r x y := by linarith
    rw [slope_def_field, le_div_iff₀ (by linarith)] at hs
    linarith
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hxy'
  · exact le_rfl
  rcases eq_or_lt_of_le hy.2 with hyq | hyq
  · -- `y = q`: pass to the limit from the left
    subst hyq
    have hcont : ContinuousWithinAt (fun z => r z - z) (Ioo x y) y :=
      ((hc y ⟨hx.1.trans hxy, hq.2⟩).sub continuousWithinAt_id).mono
        fun z hz => ⟨hx.1.trans hz.1.le, hz.2.le.trans hq.2⟩
    have : (𝓝[Ioo x y] y).NeBot := right_nhdsWithin_Ioo_neBot hxy'
    refine ge_of_tendsto hcont ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact hopen x z hx.1 hz.1 hz.2
  · exact hopen x y hx.1 hxy' hyq

/-- **Base case of the derivative-free (C1) invariant.** Let `r` be concave and continuous on
`[0, 1]` with `r(0) ≥ 0`, `0 < q ≤ 1`, `r(q) = v * q`, `sellQuantile r v = q`, and `1 ≤
rightSlope r u` for every `u ∈ (0, q)`. Then `p ↦ (p - 1) * sellQuantile r p` is antitone on
`[v, ∞)`. -/
theorem antitoneOn_g_of_C1 (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1))
    (hr0 : 0 ≤ r 0) {v q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) (hrq : r q = v * q)
    (hsv : sellQuantile r v = q) (hC1 : ∀ u ∈ Ioo 0 q, 1 ≤ rightSlope r u) :
    AntitoneOn (fun p => (p - 1) * sellQuantile r p) (Ici v) := by
  have hmono := monotoneOn_sub_id_of_C1 hr hc hq hC1
  -- at a price `p ≥ v` with `s(p) < 1`, `g(p) = r(s(p)) - s(p)`
  have hg : ∀ p, sellQuantile r p < 1 →
      (p - 1) * sellQuantile r p = r (sellQuantile r p) - sellQuantile r p := by
    intro p hs1
    rw [sub_mul, one_mul, mul_sellQuantile_eq hc hr0 hs1]
  have hs_le : ∀ p, v ≤ p → sellQuantile r p ≤ q := fun p hp =>
    hsv ▸ sellQuantile_antitone hr0 hp
  have hs_mem : ∀ p, sellQuantile r p ∈ Icc (0 : ℝ) 1 := fun p => (sellQuantile_mem hc hr0 p).1
  intro x hx y hy hxy
  simp only
  have hsx := hs_le x hx
  have hsy := hs_le y hy
  have hyx : sellQuantile r y ≤ sellQuantile r x := sellQuantile_antitone hr0 hxy
  rcases lt_or_eq_of_le (hs_mem x).2 with hx1 | hx1
  · have hy1 : sellQuantile r y < 1 := lt_of_le_of_lt hyx hx1
    rw [hg x hx1, hg y hy1]
    exact hmono ⟨(hs_mem y).1, hsy⟩ ⟨(hs_mem x).1, hsx⟩ hyx
  · -- `s(x) = 1` forces `q = 1` and `x = v = r 1`
    have hq1 : q = 1 := le_antisymm hq.2 (hx1 ▸ hsx)
    have hxv : x ≤ v := by
      have := (sellQuantile_mem hc hr0 x).2
      rw [hx1, mul_one] at this
      rw [hq1, mul_one] at hrq
      linarith
    have hxv' : x = v := le_antisymm hxv hx
    rcases lt_or_eq_of_le (hs_mem y).2 with hy1 | hy1
    · rw [hx1, hg y hy1, mul_one]
      have := hmono ⟨(hs_mem y).1, hsy⟩ ⟨hq.1.le, le_rfl⟩ (hsy)
      simp only at this
      rw [hrq, hq1, mul_one] at this
      linarith
    · rw [hx1, hy1, mul_one, mul_one]
      have := (sellQuantile_mem hc hr0 y).2
      rw [hy1, mul_one] at this
      rw [hq1, mul_one] at hrq
      linarith

end MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum
