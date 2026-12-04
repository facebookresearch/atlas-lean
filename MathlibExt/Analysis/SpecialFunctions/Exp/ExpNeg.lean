/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# `x exp (-x)` and `1 - exp (-x)`

Two elementary facts about the decaying exponential.

* `x exp (-x)` attains its maximum `exp (-1)` only at `x = 1`: Mathlib's
  `Real.mul_exp_neg_le_exp_neg_one` gives the bound, and `Real.mul_exp_neg_lt_exp_neg_one` its
  strict form away from `x = 1`.
* `1 - exp (-x) ~ x` as `x → 0`, in the form used for a small rate `T / N`, `N → ∞`:
  `1 - exp (-T / N) ~ T / N` (`Real.isEquivalent_one_sub_exp_neg_div_atTop`), and, for `T ≠ 0`,
  inverting it, `T / (1 - exp (-T / N)) ~ N` (`Real.isEquivalent_div_one_sub_exp_neg_div_atTop`).
-/

@[expose] public section

open Filter Topology Asymptotics

namespace Real

/-- `x exp (-x) < exp (-1)` for every `x ≠ 1`: the maximum `exp (-1)` of `x exp (-x)` is attained
only at `x = 1`. -/
theorem mul_exp_neg_lt_exp_neg_one {x : ℝ} (hx : x ≠ 1) : x * exp (-x) < exp (-1) := by
  have h := add_one_lt_exp (sub_ne_zero.2 hx)
  rw [sub_add_cancel] at h
  calc x * exp (-x) < exp (x - 1) * exp (-x) := mul_lt_mul_of_pos_right h (exp_pos _)
    _ = exp (-1) := by rw [← exp_add]; ring_nf

/-- **`1 - exp (-T / N) ≈ T / N` for `N ≫ T`**: for every real `T`, `1 - exp (-T / N)` and `T / N`
are asymptotically equivalent as `N → ∞`. -/
theorem isEquivalent_one_sub_exp_neg_div_atTop (T : ℝ) :
    (fun N : ℝ => 1 - exp (-T / N)) ~[atTop] fun N => T / N := by
  rcases eq_or_ne T 0 with rfl | hT
  · simpa using IsEquivalent.refl
  apply isEquivalent_of_tendsto_one
  have hd : HasDerivAt (fun x : ℝ => 1 - exp (-x)) 1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).neg.exp).const_sub 1
  have hk : Tendsto (fun N : ℝ => T / N) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.div_atTop tendsto_id, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact div_ne_zero hT hN.ne'
  refine (hd.tendsto_slope_zero.comp hk).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  simp only [Function.comp_apply, zero_add, neg_zero, exp_zero, sub_self, sub_zero,
    smul_eq_mul, Pi.div_apply, neg_div]
  rw [inv_mul_eq_div]

/-- **Inverting `1 - exp (-T / N) ≈ T / N`**: for `T ≠ 0`, `T / (1 - exp (-T / N))` is
asymptotically equivalent to `N` as `N → ∞`. -/
theorem isEquivalent_div_one_sub_exp_neg_div_atTop {T : ℝ} (hT : T ≠ 0) :
    (fun N : ℝ => T / (1 - exp (-T / N))) ~[atTop] fun N => N := by
  have h := (IsEquivalent.refl (u := fun _ : ℝ => T) (l := atTop)).div
    (isEquivalent_one_sub_exp_neg_div_atTop T)
  refine h.congr_right ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  simp only [Pi.div_apply]
  field_simp

end Real
