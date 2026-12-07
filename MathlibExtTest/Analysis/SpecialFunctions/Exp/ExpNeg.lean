/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.Exp.ExpNeg
import Mathlib.Tactic.NormNum

/-!
# Tests for `x exp (-x)` and `1 - exp (-x)`

The strict maximum of `x exp (-x)` at concrete points, the boundary case `x = 1`, the
small-rate equivalence in limit form, and its inversion; the concavity and convexity of
`t exp (-2 t)` on either side of its inflection point `1`.
-/

@[expose] public section

open Filter Topology Asymptotics

namespace MathlibExtTest.Analysis.SpecialFunctions.Exp.ExpNeg

/-- `2 exp (-2) < exp (-1)` and `0 · exp 0 < exp (-1)`. -/
example : 2 * Real.exp (-2) < Real.exp (-1) ∧ 0 * Real.exp (-0) < Real.exp (-1) :=
  ⟨Real.mul_exp_neg_lt_exp_neg_one (by norm_num), Real.mul_exp_neg_lt_exp_neg_one (by norm_num)⟩

/-- Boundary: at `x = 1` the bound is attained, so the strict form needs `x ≠ 1`. -/
example : 1 * Real.exp (-1) = Real.exp (-1) := one_mul _

/-- The equivalence in limit form: `N (1 - exp (-T / N)) → T` as `N → ∞`. -/
example (T : ℝ) (hT : T ≠ 0) :
    Tendsto (fun N : ℝ => N * (1 - Real.exp (-T / N))) atTop (𝓝 T) := by
  have hv : ∀ᶠ N : ℝ in atTop, T / N ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact div_ne_zero hT hN.ne'
  have h := ((isEquivalent_iff_tendsto_one hv).1
    (Real.isEquivalent_one_sub_exp_neg_div_atTop T)).mul_const T
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  simp only [Pi.div_apply]
  field_simp

/-- At `T = 0` both sides vanish identically. -/
example : (fun N : ℝ => 1 - Real.exp (-0 / N)) ~[atTop] fun N => 0 / N :=
  Real.isEquivalent_one_sub_exp_neg_div_atTop 0

/-- The inversion in limit form: `T / (N (1 - exp (-T / N))) → 1` as `N → ∞`, here for `T = 3`. -/
example : Tendsto (fun N : ℝ => 3 / (1 - Real.exp (-3 / N)) / N) atTop (𝓝 1) := by
  have h := Real.isEquivalent_div_one_sub_exp_neg_div_atTop (T := 3) (by norm_num)
  exact (isEquivalent_iff_tendsto_one (eventually_gt_atTop 0 |>.mono fun _ h => h.ne')).1 h

/-- Junk value: with `T = 0` the left side is `0 / 0 = 0`, not equivalent to `N`, so the
inversion needs `T ≠ 0`. -/
example (N : ℝ) : (0 : ℝ) / (1 - Real.exp (-0 / N)) = 0 := by simp

/-- `t exp (-2 t)` is concave on `(-∞, 1]` and convex on `[1, ∞)`. -/
example : ConcaveOn ℝ (Set.Iic 1) (fun t => t * Real.exp (-(2 * t))) ∧
    ConvexOn ℝ (Set.Ici 1) (fun t => t * Real.exp (-(2 * t))) := by
  have h : (2 : ℝ) / 2 = 1 := by norm_num
  have h1 := Real.concaveOn_mul_exp_neg_mul (k := 2) two_pos
  have h2 := Real.convexOn_mul_exp_neg_mul (k := 2) two_pos
  rw [h] at h1 h2
  exact ⟨h1, h2⟩

end MathlibExtTest.Analysis.SpecialFunctions.Exp.ExpNeg
