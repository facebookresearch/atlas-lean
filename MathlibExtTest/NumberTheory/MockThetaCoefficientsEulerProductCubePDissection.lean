/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MockThetaCoefficientsEulerProductCubePDissection

/-!
# Tests for the p-dissection of the cube of Euler's product

These tests specialize the identity at three and compute ordinary and central coefficients
at five, including ordinary residue classes on both sides of the center.

Source: Sabi Biswas and Nipen Saikia, *Arithmetic Properties of the Coefficients of Some Mock
Theta Functions*, INTEGERS 25 (2025), Article A72, Lemma 3.
-/

open PowerSeries MetaMathlibExt

namespace MathlibExtTest.NumberTheory.MockThetaCoefficientsEulerProductCubePDissection

example : qEulerProduct 1 ^ 3 =
    PowerSeries.mk (fun e => ∑ n ∈ Finset.range (e + 1),
      if 3 * n * (3 * n + 1) / 2 = e then
        (-1) ^ n * ((6 * n + 1 : ℕ) : ℤ) else 0) +
    X ^ 3 * PowerSeries.mk (fun e => ∑ n ∈ Finset.range (e + 1),
      if 3 * n * (3 * n + 5) / 2 = e then
        (-1) ^ n * ((6 * n + 5 : ℕ) : ℤ) else 0) -
    3 * X * qEulerProduct 9 ^ 3 := by
  simpa [show (Finset.range 3).erase 1 = {0, 2} from by decide,
    sub_eq_add_neg, mul_assoc, add_assoc] using
    (eulerProduct_cube_p_dissection 3 (by decide) (by decide)).1

example : coeff 1 (qEulerProduct 1 ^ 3) = -3 := by
  have h := congrArg (coeff 1) (eulerProduct_cube_p_dissection 5 (by decide) (by decide)).1
  norm_num [show (Finset.range 5).erase 2 = {0, 1, 3, 4} from by decide,
    Finset.sum_range_succ, mul_assoc, coeff_X_pow_mul'] at h
  exact h

example : coeff 3 (qEulerProduct 1 ^ 3) = 5 := by
  have h := congrArg (coeff 3) (eulerProduct_cube_p_dissection 5 (by decide) (by decide)).1
  norm_num [show (Finset.range 5).erase 2 = {0, 1, 3, 4} from by decide,
    Finset.sum_range_succ, mul_assoc, coeff_X_pow_mul', coeff_zero_eq_constantCoeff,
    constantCoeff_qEulerProduct] at h
  exact h

example : coeff 6 (qEulerProduct 1 ^ 3) = -7 := by
  have hz : coeff 3 (qEulerProduct 25 ^ 3) = 0 := by
    rw [qEulerProduct_eq_expand 25 (by decide), ← map_pow, coeff_expand]
    simp
  have h := congrArg (coeff 6) (eulerProduct_cube_p_dissection 5 (by decide) (by decide)).1
  norm_num [show (Finset.range 5).erase 2 = {0, 1, 3, 4} from by decide,
    Finset.sum_range_succ, mul_assoc, coeff_X_pow_mul', hz] at h
  exact h

example (k : ℕ) (hk : k ∈ ({0, 1, 3, 4} : Finset ℕ)) :
    ¬ (k ^ 2 + k) / 2 ≡ 3 [MOD 5] := by
  apply (eulerProduct_cube_p_dissection 5 (by decide) (by decide)).2 k
  simpa only [show (Finset.range 5).erase 2 = {0, 1, 3, 4} from by decide] using hk

end MathlibExtTest.NumberTheory.MockThetaCoefficientsEulerProductCubePDissection
