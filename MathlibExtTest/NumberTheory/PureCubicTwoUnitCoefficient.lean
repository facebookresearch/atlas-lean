/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PureCubicTwoUnitCoefficient

#print axioms AdjoinRoot.pure_cubic_two_unit_power_quadratic_coefficient

open Polynomial AdjoinRoot

-- Writing C(n) for the coefficient of t² in (t - 1)ⁿ: C(0) = C(1) = 0, both valuation clauses at
-- m = -3 give order 2, C(-1) ≡ 1 (mod 3), and C(3) = -3 fixes the sign of the coordinate.
example : ∃ v : (AdjoinRoot (X ^ 3 - C (2 : ℤ)))ˣ,
    (v : AdjoinRoot (X ^ 3 - C (2 : ℤ))) = root (X ^ 3 - C 2) - 1 ∧
      let Cc := fun n : ℤ =>
        (modByMonicHom (show (X ^ 3 - C (2 : ℤ)).Monic by monicity!) (↑(v ^ n))).coeff 2
      Cc 0 = 0 ∧ Cc 1 = 0 ∧ padicValInt 3 (Cc (3 * -3)) = 2 ∧
        padicValInt 3 (Cc (3 * -3 + 1)) = 2 ∧ Cc (-1) % 3 = 1 ∧ Cc 3 = -3 := by
  obtain ⟨v, hv, hval, hmod, hzero⟩ := pure_cubic_two_unit_power_quadratic_coefficient
  refine ⟨v, hv, ?_⟩
  intro Cc
  have h3 : padicValInt 3 (-3) = 1 := by simp [padicValInt]
  obtain ⟨a, b⟩ := hval (-3) (by norm_num)
  refine ⟨(hzero 0).2 (Or.inl rfl), (hzero 1).2 (Or.inr rfl), by rw [a, h3], by rw [b, h3],
    by simpa only [show (3 : ℤ) * -1 + 2 = -1 by norm_num] using hmod (-1), ?_⟩
  have hF : (X ^ 3 - C (2 : ℤ)).Monic := by monicity!
  have third : root (X ^ 3 - C (2 : ℤ)) ^ 3 = 2 := by
    have h := mk_self (f := X ^ 3 - C (2 : ℤ))
    simpa only [map_sub, map_pow, mk_X, mk_C, map_ofNat, sub_eq_zero] using h
  have e : (↑(v ^ (3 : ℤ)) : AdjoinRoot (X ^ 3 - C (2 : ℤ))) =
      mk (X ^ 3 - C 2) (C 1 + C 3 * X + C (-3) * X ^ 2) := by
    rw [zpow_ofNat, Units.val_pow_eq_pow_val, hv]
    simp only [map_add, map_mul, map_pow, mk_X, map_one, map_ofNat, map_neg]
    linear_combination third
  show (modByMonicHom hF (↑(v ^ (3 : ℤ)))).coeff 2 = -3
  rw [e, modByMonicHom_mk, (modByMonic_eq_self_iff hF).mpr (by
    rw [degree_X_pow_sub_C (by decide : 0 < 3)]; compute_degree!)]
  simp only [coeff_add, coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow]; norm_num
