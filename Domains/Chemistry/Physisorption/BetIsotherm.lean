/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The Brunauer–Emmett–Teller adsorption isotherm

For saturation vapor pressure `p° > 0`, the relative pressure is `x = p / p°`. The BET model
gives the specific amount adsorbed in terms of the specific monolayer capacity `nₘ` and the
constant `C`. When `0 < nₘ`, `0 < C`, and `0 < x < 1`, the uptake equation is equivalent to
the linear BET form. This exact linearity is a property of the model, not of measured data.

## References

- M. Thommes et al., “Physisorption of gases, with special reference to the evaluation of
  surface area and pore size distribution (IUPAC Technical Report)”, *Pure Appl. Chem.* 87
  (2015), 1051–1069, §5.1.1, Eq. (4) (linear BET plot); §5.1.2 (choice of fitting range).
  <https://doi.org/10.1515/pac-2014-1117>
-/

@[expose] public section

namespace Domains.Chemistry.Physisorption.BetIsotherm

open Set Filter
open scoped Topology

/-- For real `nₘ`, `C`, and `x`, the BET uptake is `nₘ C x / ((1 − x)(1 − x + C x))`.
Its physical domain is `0 < nₘ`, `0 < C`, and `0 ≤ x < 1`. -/
noncomputable def betUptake (nₘ C x : ℝ) : ℝ := nₘ * C * x / ((1 - x) * (1 - x + C * x))

/-- For real uptake `n` and relative pressure `x`, the BET plot ordinate is `x / (n (1 − x))`.
The linear BET plot uses this quotient when `n ≠ 0` and `0 < x < 1`. -/
noncomputable def betLinearTerm (n x : ℝ) : ℝ := x / (n * (1 - x))

/-- If `0 < C` and `0 ≤ x < 1`, the denominator factor `1 − x + C x` is positive. -/
theorem bet_factor_pos {C x : ℝ} (hC : 0 < C) (hx : x ∈ Ico 0 1) : 0 < 1 - x + C * x :=
  add_pos_of_pos_of_nonneg (sub_pos.mpr hx.2) (mul_nonneg hC.le hx.1)

/-- If `0 < C` and `0 ≤ x < 1`, the BET denominator `(1 − x)(1 − x + C x)` is positive. -/
theorem bet_denominator_pos {C x : ℝ} (hC : 0 < C) (hx : x ∈ Ico 0 1) :
    0 < (1 - x) * (1 - x + C * x) :=
  mul_pos (sub_pos.mpr hx.2) (bet_factor_pos hC hx)

/-- For every real `nₘ` and `C`, uptake at relative pressure zero is zero. -/
@[simp] theorem betUptake_zero (nₘ C : ℝ) : betUptake nₘ C 0 = 0 := by
  simp [betUptake]

/-- If `0 < nₘ`, `0 < C`, and `0 < x < 1`, the BET uptake is strictly positive. -/
theorem betUptake_pos {nₘ C x : ℝ} (hm : 0 < nₘ) (hC : 0 < C) (hx : x ∈ Ioo 0 1) :
    0 < betUptake nₘ C x :=
  div_pos (mul_pos (mul_pos hm hC) hx.1) (bet_denominator_pos hC ⟨hx.1.le, hx.2⟩)

/-- For `0 < nₘ`, `0 < C`, `0 < x < 1`, and any real `n`, the equality `n = betUptake nₘ C x`
means exactly that `n ≠ 0` and `x / (n (1 − x)) = 1 / (nₘ C) + ((C − 1) / (nₘ C)) x`. -/
theorem eq_betUptake_iff_linear {nₘ C x n : ℝ} (hm : 0 < nₘ) (hC : 0 < C)
    (hx : x ∈ Ioo 0 1) : n = betUptake nₘ C x ↔ n ≠ 0 ∧
      x / (n * (1 - x)) = 1 / (nₘ * C) + (C - 1) / (nₘ * C) * x := by
  have hd := (bet_denominator_pos hC ⟨hx.1.le, hx.2⟩).ne'
  have hline : 1 / (nₘ * C) + (C - 1) / (nₘ * C) * x = (1 - x + C * x) / (nₘ * C) := by
    ring
  rw [hline]
  have cross (hn : n ≠ 0) : x / (n * (1 - x)) = (1 - x + C * x) / (nₘ * C) ↔
      n = betUptake nₘ C x := by
    rw [div_eq_div_iff (mul_ne_zero hn (sub_ne_zero.mpr hx.2.ne')) (mul_pos hm hC).ne',
      betUptake, eq_div_iff hd]
    constructor <;> intro h <;> linear_combination -h
  constructor
  · intro h
    have hn : n ≠ 0 := h ▸ (betUptake_pos hm hC hx).ne'
    exact ⟨hn, (cross hn).mpr h⟩
  · rintro ⟨hn, h⟩
    exact (cross hn).mp h

/-- If `0 < nₘ`, `0 < C`, and `0 < x < 1`, the BET ordinate evaluated at model uptake is
`1 / (nₘ C) + ((C − 1) / (nₘ C)) x`. -/
theorem betLinearTerm_betUptake {nₘ C x : ℝ} (hm : 0 < nₘ) (hC : 0 < C)
    (hx : x ∈ Ioo 0 1) : betLinearTerm (betUptake nₘ C x) x =
      1 / (nₘ * C) + (C - 1) / (nₘ * C) * x :=
  ((eq_betUptake_iff_linear hm hC hx).mp rfl).2

/-- For real slope `s` and intercept `i`, the fitted monolayer capacity is `1 / (s + i)`.
The admissible fit has `0 < i` and `0 < s + i`. -/
noncomputable def betMonolayerCapacity (s i : ℝ) : ℝ := 1 / (s + i)

/-- For real slope `s` and intercept `i`, the fitted BET constant is `1 + s / i`.
The admissible fit has `0 < i` and `0 < s + i`; the slope itself need not be positive. -/
noncomputable def betConstant (s i : ℝ) : ℝ := 1 + s / i

/-- If `0 < i` and `0 < s + i`, the fitted parameters `nₘ = 1 / (s + i)` and `C = 1 + s / i`
are both positive and give precisely the intercept `1 / (nₘ C) = i` and slope
`(C − 1) / (nₘ C) = s`. -/
theorem bet_parameters_of_fit {s i : ℝ} (hi : 0 < i) (hs : 0 < s + i) :
    let nₘ := betMonolayerCapacity s i
    let C := betConstant s i
    0 < nₘ ∧ 0 < C ∧ 1 / (nₘ * C) = i ∧ (C - 1) / (nₘ * C) = s := by
  have hC : betConstant s i = (s + i) / i := by
    rw [betConstant, add_div' s 1 i hi.ne', one_mul, add_comm i]
  dsimp only [betMonolayerCapacity]
  rw [hC]
  refine ⟨one_div_pos.mpr hs, div_pos hs hi, ?_, ?_⟩
  · field_simp
  · field_simp
    ring

/-- If `0 < nₘ` and `0 < C`, fitting the model slope `s = (C − 1) / (nₘ C)` and intercept
`i = 1 / (nₘ C)` returns `betMonolayerCapacity s i = nₘ` and `betConstant s i = C`. -/
theorem bet_parameters_recovered {nₘ C : ℝ} (hm : 0 < nₘ) (hC : 0 < C) :
    let s := (C - 1) / (nₘ * C)
    let i := 1 / (nₘ * C)
    betMonolayerCapacity s i = nₘ ∧ betConstant s i = C := by
  dsimp only [betMonolayerCapacity, betConstant]
  constructor
  · rw [← add_div, sub_add_cancel, one_div_div, mul_div_cancel_right₀ _ hC.ne']
  · rw [div_div_div_cancel_right₀ (mul_pos hm hC).ne', div_one, add_sub_cancel]

/-- For every real `nₘ`, if `0 < C` and `0 ≤ x < 1`, the BET uptake has two-sided derivative
`nₘ C (1 + (C − 1) x²) / ((1 − x)(1 − x + C x))²` at `x`. -/
theorem hasDerivAt_betUptake {nₘ C x : ℝ} (hC : 0 < C) (hx : x ∈ Ico 0 1) :
    HasDerivAt (betUptake nₘ C)
      (nₘ * C * (1 + (C - 1) * x ^ 2) / ((1 - x) * (1 - x + C * x)) ^ 2) x := by
  have hid := hasDerivAt_id' x
  have hsub := HasDerivAt.const_sub 1 hid
  have hg := hsub.fun_mul (hsub.fun_add (hid.const_mul C))
  apply ((hid.const_mul (nₘ * C)).fun_div hg (bet_denominator_pos hC hx).ne').congr_deriv
  ring

/-- If `0 < nₘ`, `0 < C`, and `0 ≤ x < 1`, the derivative of the BET uptake at `x` is
strictly positive, including when `C < 1`. -/
theorem deriv_betUptake_pos {nₘ C x : ℝ} (hm : 0 < nₘ) (hC : 0 < C) (hx : x ∈ Ico 0 1) :
    0 < deriv (betUptake nₘ C) x := by
  rw [(hasDerivAt_betUptake hC hx).deriv]
  apply div_pos _ (sq_pos_of_pos (bet_denominator_pos hC hx))
  apply mul_pos (mul_pos hm hC)
  have hx2 : x ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one x).mpr (by
    simpa only [abs_of_nonneg hx.1] using hx.2)
  calc
    0 < (1 - x ^ 2) + C * x ^ 2 :=
      add_pos_of_pos_of_nonneg (sub_pos.mpr hx2) (mul_nonneg hC.le (sq_nonneg x))
    _ = 1 + (C - 1) * x ^ 2 := by ring

/-- For `0 < nₘ` and `0 < C`, the BET uptake is strictly increasing on the entire
relative-pressure interval `[0, 1)`. -/
theorem strictMonoOn_betUptake {nₘ C : ℝ} (hm : 0 < nₘ) (hC : 0 < C) :
    StrictMonoOn (betUptake nₘ C) (Ico 0 1) :=
  strictMonoOn_of_deriv_pos (convex_Ico 0 1)
    (fun _ hx ↦ (hasDerivAt_betUptake hC hx).continuousAt.continuousWithinAt)
    (fun _ hx ↦ deriv_betUptake_pos hm hC (interior_subset hx))

/-- If `0 < nₘ` and `0 < C`, the BET uptake tends to `+∞` as `x` tends to `1` from below. -/
theorem tendsto_betUptake_one_left {nₘ C : ℝ} (hm : 0 < nₘ) (hC : 0 < C) :
    Tendsto (betUptake nₘ C) (𝓝[<] 1) atTop := by
  have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
  have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hid
  have hnum : Tendsto (fun x ↦ nₘ * C * x) (𝓝[<] 1) (𝓝 (nₘ * C)) := by
    simpa using (tendsto_const_nhds (x := nₘ * C)).mul hid
  have hden : Tendsto (fun x : ℝ ↦ (1 - x) * (1 - x + C * x)) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using hsub.mul (hsub.add ((tendsto_const_nhds (x := C)).mul hid))
    · filter_upwards [hid.eventually_const_lt zero_lt_one, self_mem_nhdsWithin] with x hx hx'
      exact bet_denominator_pos hC ⟨hx.le, hx'⟩
  unfold betUptake
  simpa only [div_eq_mul_inv, Function.comp_apply] using
    hnum.pos_mul_atTop (mul_pos hm hC) (tendsto_inv_nhdsGT_zero.comp hden)

/-- If `0 < nₘ`, `0 < C`, and `0 < x < 1`, the uptake equals the monolayer capacity `nₘ`
if and only if the relative pressure is `x = 1 / (1 + √C)`. -/
theorem betUptake_eq_monolayer_iff {nₘ C x : ℝ} (hm : 0 < nₘ) (hC : 0 < C)
    (hx : x ∈ Ioo 0 1) : betUptake nₘ C x = nₘ ↔ x = 1 / (1 + Real.sqrt C) := by
  have hr := Real.sqrt_nonneg C
  calc
    betUptake nₘ C x = nₘ ↔ C * x = (1 - x) * (1 - x + C * x) := by
      rw [betUptake, div_eq_iff (bet_denominator_pos hC ⟨hx.1.le, hx.2⟩).ne',
        mul_assoc, mul_right_inj' hm.ne']
    _ ↔ (1 - x) ^ 2 = (Real.sqrt C * x) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hC.le]
      constructor <;> intro h <;> linear_combination -h
    _ ↔ 1 - x = Real.sqrt C * x := sq_eq_sq₀ (sub_nonneg.mpr hx.2.le) (mul_nonneg hr hx.1.le)
    _ ↔ x = 1 / (1 + Real.sqrt C) := by
      rw [eq_div_iff (add_pos_of_pos_of_nonneg one_pos hr).ne']
      constructor <;> intro h <;> linear_combination -h

end Domains.Chemistry.Physisorption.BetIsotherm
