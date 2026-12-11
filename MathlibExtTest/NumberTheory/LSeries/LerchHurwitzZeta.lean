/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LSeries.LerchHurwitzZeta

/-! # Tests for Lerch's formula for the Hurwitz zeta function at `s = 0`

Both cases of `MetaMathlibExt.hurwitzZeta_zero_and_deriv`: `a = 1/2`, where no terms are
subtracted, and `a = 5/2`, where two terms are subtracted.
-/

namespace MathlibExtTest.NumberTheory.LSeries.LerchHurwitzZeta

open HurwitzZeta

/-- Case `k = 0` (`0 < a ≤ 1`) at `a = 1/2`: no terms are subtracted, and Lerch's formula with
`Γ(1/2) = √π` gives `ζ(0, 1/2) = 0` and `∂ζ/∂s(0, 1/2) = -log 2 / 2`. -/
example : hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle) 0 = 0 ∧
    HasDerivAt (hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle)) ((-(Real.log 2 / 2) : ℝ) : ℂ) 0 := by
  have h := MetaMathlibExt.hurwitzZeta_zero_and_deriv (1 / 2) (by norm_num)
  have hk : ⌈(1 / 2 : ℝ)⌉₊ = 1 := Nat.ceil_eq_iff (by norm_num) |>.2 ⟨by norm_num, by norm_num⟩
  simp only [hk, Nat.sub_self, Finset.range_zero, Finset.sum_empty, sub_zero,
    Nat.cast_zero] at h
  refine ⟨by rw [h.1]; norm_num, ?_⟩
  convert h.2 using 2
  rw [Real.Gamma_one_half_eq, Real.log_sqrt Real.pi_pos.le,
    Real.log_mul (by norm_num) Real.pi_pos.ne']
  ring

/-- Case `k > 0` at `a = 5/2`: here `k = 2` and `b = 1/2`, two terms are subtracted, and Lerch's
formula with `Γ(5/2) = 3√π/4` gives the value `-2` and the derivative `log 3 - (5/2) log 2`. -/
example :
    let zeta : ℂ → ℂ := fun s ↦ hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle) s -
      ((1 / 2 : ℝ) : ℂ) ^ (-s) - ((3 / 2 : ℝ) : ℂ) ^ (-s)
    zeta 0 = -2 ∧ HasDerivAt zeta ((Real.log 3 - 5 / 2 * Real.log 2 : ℝ) : ℂ) 0 := by
  intro zeta
  have h := MetaMathlibExt.hurwitzZeta_zero_and_deriv (5 / 2) (by norm_num)
  have hk : ⌈(5 / 2 : ℝ)⌉₊ = 3 := Nat.ceil_eq_iff (by norm_num) |>.2 ⟨by norm_num, by norm_num⟩
  have hb : (5 / 2 : ℝ) - ((3 - 1 : ℕ) : ℝ) = 1 / 2 := by norm_num
  simp only [hk, hb] at h
  have hz : (fun s : ℂ ↦ hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle) s -
      ∑ j ∈ Finset.range (3 - 1), ((1 / 2 + (j : ℝ) : ℝ) : ℂ) ^ (-s)) = zeta := by
    ext s
    simp only [zeta, show 3 - 1 = 2 from rfl, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    ring
  rw [hz] at h
  have hΓ : Real.Gamma (5 / 2) = 3 / 4 * Real.sqrt Real.pi := by
    rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have h0 := congrFun hz 0
  refine ⟨by rw [← h0, h.1]; norm_num, ?_⟩
  convert h.2 using 2
  rw [hΓ, Real.log_mul (by norm_num) (Real.sqrt_pos.2 Real.pi_pos).ne',
    Real.log_sqrt Real.pi_pos.le, Real.log_mul (by norm_num) Real.pi_pos.ne',
    Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast
  ring

end MathlibExtTest.NumberTheory.LSeries.LerchHurwitzZeta
