/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.KinkCurve
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Tests for selling quantiles of affine and kinked curves

Tests `sellQuantile_eq_of_forall_lt`, `sellQuantile_eq_div_of_affine`,
`sellQuantile_eq_div_of_kink`, `interceptHull_eq_segment`, and
`sellQuantile_interceptHull_eq_div_of_kink` on the piecewise-linear Lemma 2 curve
`r(q) = min (1/4 + q) (1 - q)` (knot `a = 3/8`, `r(0) = 1/4`, `r(3/8) = 5/8`, slope `1` on
`[0, 3/8]` and slope `-1` on `[3/8, 1]`, cutoff `β = 5/3`):
* At `β = 5/3`, `sellQuantile r (5/3) = 3/8` by maximality.
* At `p = 2 > 5/3`, `sellQuantile r 2 = (1/4) / (2 - 1) = 1/4` by `sellQuantile_eq_div_of_affine`
  and by `sellQuantile_eq_div_of_kink`.
* Raising the intercept from `1/4` to `1/2 ∈ (1/4, 1]` replaces `[0, 3/8]` with the segment from
  `(0, 1/2)` to `(3/8, 5/8)` (`interceptHull r (1/2) (1/4) = 7/12`), and at `p = 2 > 5/3` gives
  `sellQuantile (interceptHull r (1/2)) 2 = (1/2) / (2 - 1/3) = 3/10`.
* Standard-axiom checks on all five public theorems.
-/

namespace MathlibExtTest.GameTheory.MechanismDesign.KinkCurve

open Set Filter Topology
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

private noncomputable def r (q : ℝ) : ℝ := min (1 / 4 + q) (1 - q)

private theorem cont_r : ContinuousOn r (Icc 0 1) := by
  unfold r; fun_prop

private theorem concave_r : ConcaveOn ℝ (Icc 0 1) r := by
  have h1 : ConcaveOn ℝ (Icc 0 1) (fun q : ℝ => 1 / 4 + q) :=
    (concaveOn_const (1 / 4 : ℝ) (convex_Icc 0 1)).add (concaveOn_id (convex_Icc 0 1))
  have h2 : ConcaveOn ℝ (Icc 0 1) (fun q : ℝ => 1 - q) :=
    (concaveOn_const (1 : ℝ) (convex_Icc 0 1)).sub (convexOn_id (convex_Icc 0 1))
  exact h1.inf h2

private theorem r_eq_left {q : ℝ} (hq : q ≤ 3 / 8) : r q = 1 / 4 + q :=
  min_eq_left (by linarith)

private theorem r_eq_right {q : ℝ} (hq : 3 / 8 ≤ q) : r q = 1 - q :=
  min_eq_right (by linarith)

private theorem rightSlope_kink : rightSlope r (3 / 8) = -1 := by
  have hev : r =ᶠ[𝓝[>] (3 / 8 : ℝ)] fun x : ℝ => 1 - x := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact r_eq_right (le_of_lt hx)
  have hd : HasDerivAt (fun x : ℝ => (1 : ℝ) - x) (-1) (3 / 8) := by
    simpa using (hasDerivAt_id (3 / 8 : ℝ)).const_sub 1
  rw [rightSlope, hev.derivWithin_eq (r_eq_right le_rfl)]
  exact hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi (3 / 8))

private theorem sellQuantile_five_thirds : sellQuantile r (5 / 3) = 3 / 8 := by
  refine sellQuantile_eq_of_forall_lt (by norm_num [r]) ⟨by norm_num, by norm_num⟩
    (by norm_num [r]) fun x hx hgt => ?_
  rw [r_eq_right hgt.le]
  linarith

private theorem sellQuantile_two_eq_quarter : sellQuantile r 2 = 1 / 4 := by
  have h := sellQuantile_eq_div_of_affine (r := r) (β := 5 / 3) (Q := 3 / 8) (b := 1 / 4) (m := 1)
    cont_r (by norm_num [r]) sellQuantile_five_thirds (by norm_num)
    (fun q hq => by rw [r_eq_left hq.2]; ring) (by norm_num) (by norm_num) (p := 2) (by norm_num)
  linarith

private theorem sellQuantile_two_eq_quarter_of_kink : sellQuantile r 2 = 1 / 4 := by
  have h := sellQuantile_eq_div_of_kink (r := r) (Q := 3 / 8) (b := 1 / 4) (m := 1) (β := 5 / 3)
    concave_r ⟨by norm_num, by norm_num⟩ (fun q hq => by rw [r_eq_left hq.2]; ring)
    (by norm_num) (by norm_num) (by rw [rightSlope_kink]; norm_num)
    (by norm_num [r]) (p := 2) (by norm_num)
  linarith

private theorem hull_half_at_quarter : interceptHull r (1 / 2) (1 / 4) = 7 / 12 := by
  have hseg := interceptHull_eq_segment (r := r) (Q := 3 / 8) (b := 1 / 4) (m := 1)
    concave_r ⟨by norm_num, by norm_num⟩ (fun q hq => by rw [r_eq_left hq.2]; ring)
    cont_r (c := 1 / 2) (by norm_num) (by rw [rightSlope_kink]; norm_num)
    (q := 1 / 4) ⟨by norm_num, by norm_num⟩
  linarith

private theorem sellQuantile_hull_half_two :
    sellQuantile (interceptHull r (1 / 2)) 2 = 3 / 10 := by
  have hmono : MonotoneOn r (Icc (0 : ℝ) (3 / 8)) := by
    intro x hx y hy hxy
    rw [r_eq_left hx.2, r_eq_left hy.2]
    linarith
  have hlin : ∀ q ∈ Icc (3 / 8 : ℝ) 1, r q = r (3 / 8) * (1 - q) / (1 - 3 / 8) := by
    intro q hq
    rw [r_eq_right hq.1, r_eq_right le_rfl]
    ring
  have h := sellQuantile_interceptHull_eq_div_of_kink (r := r) (Q := 3 / 8) (b := 1 / 4) (m := 1)
    (β := 5 / 3) concave_r ⟨by norm_num, by norm_num⟩ (fun q hq => by rw [r_eq_left hq.2]; ring)
    (by norm_num) (by norm_num) (by rw [rightSlope_kink]; norm_num) (a := 3 / 8) cont_r
    (by norm_num [r]) (by norm_num) (by norm_num) hmono hlin (c := 1 / 2)
    (by norm_num) (by rw [rightSlope_kink]; norm_num) (p := 2) (by norm_num)
  linarith

#print axioms MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw.sellQuantile_eq_of_forall_lt
#print axioms MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw.sellQuantile_eq_div_of_affine
#print axioms MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw.sellQuantile_eq_div_of_kink
#print axioms MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw.interceptHull_eq_segment
#print axioms MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw.sellQuantile_interceptHull_eq_div_of_kink

end MathlibExtTest.GameTheory.MechanismDesign.KinkCurve
