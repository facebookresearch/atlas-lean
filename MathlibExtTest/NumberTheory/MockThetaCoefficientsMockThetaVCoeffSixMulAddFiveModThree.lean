/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MockThetaCoefficientsMockThetaVCoeffSixMulAddFiveModThree

/-!
# Tests for `mockThetaV_coeff_six_mul_add_five_mod_three`

The congruence $P_v(6n+5) \equiv 0 \pmod 3$ is applied at $n = 0$ ($P_v(5) = 3$) and at
$n = 2$ ($P_v(17) = 27$), and restated as divisibility by $3$ and as vanishing in `ZMod 3`.
The residue class $6n+5$ matters: $P_v(1) = 1$ is not divisible by $3$.
-/

open PowerSeries MetaMathlibExt

namespace MathlibExtTest.NumberTheory.MockThetaCoefficientsMockThetaVCoeffSixMulAddFiveModThree

/-- The case `n = 0`: the coefficient of `q^5` in `v(q)` is divisible by `3`. -/
example : coeff 5 mockThetaV ≡ 0 [ZMOD 3] := by
  simpa using mockThetaV_coeff_six_mul_add_five_mod_three 0

/-- The case `n = 2`: the coefficient of `q^17` in `v(q)` is divisible by `3`. -/
example : coeff 17 mockThetaV ≡ 0 [ZMOD 3] :=
  mockThetaV_coeff_six_mul_add_five_mod_three 2

/-- Divisibility form of the congruence. -/
example (n : ℕ) : (3 : ℤ) ∣ coeff (6 * n + 5) mockThetaV :=
  Int.modEq_zero_iff_dvd.mp (mockThetaV_coeff_six_mul_add_five_mod_three n)

/-- The coefficients of `q^{6n+5}` vanish after reduction modulo `3`. -/
example (n : ℕ) : ((coeff (6 * n + 5) mockThetaV : ℤ) : ZMod 3) = 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr
    (Int.modEq_zero_iff_dvd.mp (mockThetaV_coeff_six_mul_add_five_mod_three n))

/-- The congruence does not extend to the residue class of `1`: `P_v(1) = 1`. -/
example : ¬ coeff 1 mockThetaV ≡ 0 [ZMOD 3] := by
  rw [coeff_mockThetaV_zero_one.2]
  decide

end MathlibExtTest.NumberTheory.MockThetaCoefficientsMockThetaVCoeffSixMulAddFiveModThree
