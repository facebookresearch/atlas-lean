/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianInvolutionEGFQEqExp
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Tests for the excedance generating function of involutions

We check the first three coefficients of the involution generating function
at the non-degenerate values `x = 2`, `q = 3` over `ℚ`.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.AssociatedStirlingEulerianInvolutionEGFQEqExp

open MetaMathlibExt

private theorem derivative_mul_linear {Y : PowerSeries ℚ} (a b : ℚ) :
    PowerSeries.derivative (Y * (PowerSeries.C a + PowerSeries.C b *
      PowerSeries.X)) =
      Y * PowerSeries.C b + (PowerSeries.C a + PowerSeries.C b *
        PowerSeries.X) * PowerSeries.derivative Y := by
  rw [Derivation.leibniz, map_add, PowerSeries.derivative_C,
    PowerSeries.derivative_C_mul_X, zero_add]
  simp only [smul_eq_mul]

example : PowerSeries.constantCoeff
    (permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm 2) (2 : ℚ) 3) = 1 := by
  rw [involutionEGF_q_eq_exp]
  have h0 : PowerSeries.constantCoeff (PowerSeries.C (3 : ℚ) * (PowerSeries.X +
      PowerSeries.C ((2 : ℚ)⁻¹ • (2 : ℚ)) * PowerSeries.X ^ 2)) = 0 := by simp
  have h0' : MvPowerSeries.constantCoeff (PowerSeries.C (3 : ℚ) *
      (PowerSeries.X + PowerSeries.C ((2 : ℚ)⁻¹ • (2 : ℚ)) *
        PowerSeries.X ^ 2)) = 0 := by
    rw [← PowerSeries.constantCoeff_eq]
    exact h0
  rw [PowerSeries.constantCoeff_eq,
    PowerSeries.constantCoeff_subst_of_constantCoeff_zero h0',
    PowerSeries.constantCoeff_exp]
  simp

example : PowerSeries.coeff 1
    (permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm 2) (2 : ℚ) 3) = 3 := by
  rw [involutionEGF_q_eq_exp]
  have h0 : PowerSeries.constantCoeff (PowerSeries.C (3 : ℚ) * (PowerSeries.X +
      PowerSeries.C ((2 : ℚ)⁻¹ • (2 : ℚ)) * PowerSeries.X ^ 2)) = 0 := by simp
  have hsubst : PowerSeries.HasSubst (PowerSeries.C (3 : ℚ) * (PowerSeries.X +
      PowerSeries.C ((2 : ℚ)⁻¹ • (2 : ℚ)) * PowerSeries.X ^ 2)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' h0
  have hder : PowerSeries.derivative (PowerSeries.subst
      (PowerSeries.C (3 : ℚ) * (PowerSeries.X +
        PowerSeries.C ((2 : ℚ)⁻¹ • (2 : ℚ)) * PowerSeries.X ^ 2))
      (PowerSeries.exp ℚ)) =
      PowerSeries.subst
        (PowerSeries.C (3 : ℚ) * (PowerSeries.X +
          PowerSeries.C ((2 : ℚ)⁻¹ • (2 : ℚ)) * PowerSeries.X ^ 2))
        (PowerSeries.exp ℚ) *
        PowerSeries.derivative (PowerSeries.C (3 : ℚ) * (PowerSeries.X +
          PowerSeries.C ((2 : ℚ)⁻¹ • (2 : ℚ)) * PowerSeries.X ^ 2)) := by
    rw [PowerSeries.derivative_subst hsubst, PowerSeries.derivative_exp ℚ]
  have hdF : PowerSeries.derivative (PowerSeries.C (3 : ℚ) * (PowerSeries.X +
      PowerSeries.C ((2 : ℚ)⁻¹ • (2 : ℚ)) * PowerSeries.X ^ 2)) =
      PowerSeries.C 3 + PowerSeries.C (3 * 2) * PowerSeries.X := by
    have hc : ((2 : ℚ)⁻¹ • (2 : ℚ)) * 2 = 2 := by
      rw [mul_two, ← add_smul]
      have h2 : (2 : ℚ)⁻¹ + (2 : ℚ)⁻¹ = 1 := by norm_num
      rw [h2, one_smul]
    have hder : PowerSeries.derivative (PowerSeries.C (3 : ℚ) *
        (PowerSeries.X + PowerSeries.C ((2 : ℚ)⁻¹ • (2 : ℚ)) *
          PowerSeries.X ^ 2)) =
        PowerSeries.C 3 * (1 + PowerSeries.C (((2 : ℚ)⁻¹ • (2 : ℚ)) * 2) *
          PowerSeries.X) := by
      rw [Derivation.leibniz, PowerSeries.derivative_C]
      simp only [smul_eq_mul, mul_zero, add_zero]
      congr 1
      rw [map_add, PowerSeries.derivative_X,
        PowerSeries.derivative_C_mul_X_sq]
    rw [hder, hc, map_mul]
    ring
  have hE : PowerSeries.constantCoeff (PowerSeries.subst
      (PowerSeries.C (3 : ℚ) * (PowerSeries.X +
        PowerSeries.C ((2 : ℚ)⁻¹ • (2 : ℚ)) * PowerSeries.X ^ 2))
      (PowerSeries.exp ℚ)) = 1 := by
    have h0' : MvPowerSeries.constantCoeff (PowerSeries.C (3 : ℚ) *
        (PowerSeries.X + PowerSeries.C ((2 : ℚ)⁻¹ • (2 : ℚ)) *
          PowerSeries.X ^ 2)) = 0 := by
      rw [← PowerSeries.constantCoeff_eq]
      exact h0
    rw [PowerSeries.constantCoeff_eq,
      PowerSeries.constantCoeff_subst_of_constantCoeff_zero h0',
      PowerSeries.constantCoeff_exp]
    simp
  have hF : PowerSeries.constantCoeff (PowerSeries.derivative
      (PowerSeries.C (3 : ℚ) * (PowerSeries.X +
        PowerSeries.C ((2 : ℚ)⁻¹ • (2 : ℚ)) * PowerSeries.X ^ 2))) = 3 := by
    rw [hdF]
    simp
  have h1 : PowerSeries.coeff 1 (PowerSeries.subst
      (PowerSeries.C (3 : ℚ) * (PowerSeries.X +
        PowerSeries.C ((2 : ℚ)⁻¹ • (2 : ℚ)) * PowerSeries.X ^ 2))
      (PowerSeries.exp ℚ)) =
      PowerSeries.constantCoeff (PowerSeries.derivative (PowerSeries.subst
        (PowerSeries.C (3 : ℚ) * (PowerSeries.X +
          PowerSeries.C ((2 : ℚ)⁻¹ • (2 : ℚ)) * PowerSeries.X ^ 2))
        (PowerSeries.exp ℚ))) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_derivative]
    simp
  rw [h1, hder, map_mul, hE, hF, one_mul]

example : PowerSeries.coeff 2
    (permExcedanceCycleEGF (IsRMinusAssociatedCyclePerm 2) (2 : ℚ) 3) =
    15 / 2 := by
  rw [involutionEGF_q_eq_exp]
  have h0 : PowerSeries.constantCoeff (PowerSeries.C (3 : ℚ) * (PowerSeries.X +
      PowerSeries.C ((2 : ℚ)⁻¹ • (2 : ℚ)) * PowerSeries.X ^ 2)) = 0 := by simp
  have hsubst : PowerSeries.HasSubst (PowerSeries.C (3 : ℚ) * (PowerSeries.X +
      PowerSeries.C ((2 : ℚ)⁻¹ • (2 : ℚ)) * PowerSeries.X ^ 2)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' h0
  have hder : PowerSeries.derivative (PowerSeries.subst
      (PowerSeries.C (3 : ℚ) * (PowerSeries.X +
        PowerSeries.C ((2 : ℚ)⁻¹ • (2 : ℚ)) * PowerSeries.X ^ 2))
      (PowerSeries.exp ℚ)) =
      PowerSeries.subst
        (PowerSeries.C (3 : ℚ) * (PowerSeries.X +
          PowerSeries.C ((2 : ℚ)⁻¹ • (2 : ℚ)) * PowerSeries.X ^ 2))
        (PowerSeries.exp ℚ) *
        PowerSeries.derivative (PowerSeries.C (3 : ℚ) * (PowerSeries.X +
          PowerSeries.C ((2 : ℚ)⁻¹ • (2 : ℚ)) * PowerSeries.X ^ 2)) := by
    rw [PowerSeries.derivative_subst hsubst, PowerSeries.derivative_exp ℚ]
  have hdF : PowerSeries.derivative (PowerSeries.C (3 : ℚ) * (PowerSeries.X +
      PowerSeries.C ((2 : ℚ)⁻¹ • (2 : ℚ)) * PowerSeries.X ^ 2)) =
      PowerSeries.C 3 + PowerSeries.C (3 * 2) * PowerSeries.X := by
    have hc : ((2 : ℚ)⁻¹ • (2 : ℚ)) * 2 = 2 := by
      rw [mul_two, ← add_smul]
      have h2 : (2 : ℚ)⁻¹ + (2 : ℚ)⁻¹ = 1 := by norm_num
      rw [h2, one_smul]
    have hder : PowerSeries.derivative (PowerSeries.C (3 : ℚ) *
        (PowerSeries.X + PowerSeries.C ((2 : ℚ)⁻¹ • (2 : ℚ)) *
          PowerSeries.X ^ 2)) =
        PowerSeries.C 3 * (1 + PowerSeries.C (((2 : ℚ)⁻¹ • (2 : ℚ)) * 2) *
          PowerSeries.X) := by
      rw [Derivation.leibniz, PowerSeries.derivative_C]
      simp only [smul_eq_mul, mul_zero, add_zero]
      congr 1
      rw [map_add, PowerSeries.derivative_X,
        PowerSeries.derivative_C_mul_X_sq]
    rw [hder, hc, map_mul]
    ring
  have hE : PowerSeries.constantCoeff (PowerSeries.subst
      (PowerSeries.C (3 : ℚ) * (PowerSeries.X +
        PowerSeries.C ((2 : ℚ)⁻¹ • (2 : ℚ)) * PowerSeries.X ^ 2))
      (PowerSeries.exp ℚ)) = 1 := by
    have h0' : MvPowerSeries.constantCoeff (PowerSeries.C (3 : ℚ) *
        (PowerSeries.X + PowerSeries.C ((2 : ℚ)⁻¹ • (2 : ℚ)) *
          PowerSeries.X ^ 2)) = 0 := by
      rw [← PowerSeries.constantCoeff_eq]
      exact h0
    rw [PowerSeries.constantCoeff_eq,
      PowerSeries.constantCoeff_subst_of_constantCoeff_zero h0',
      PowerSeries.constantCoeff_exp]
    simp
  have hF : PowerSeries.constantCoeff (PowerSeries.derivative
      (PowerSeries.C (3 : ℚ) * (PowerSeries.X +
        PowerSeries.C ((2 : ℚ)⁻¹ • (2 : ℚ)) * PowerSeries.X ^ 2))) = 3 := by
    rw [hdF]
    simp
  have hdYcc : PowerSeries.constantCoeff (PowerSeries.derivative
      (PowerSeries.subst
        (PowerSeries.C (3 : ℚ) * (PowerSeries.X +
          PowerSeries.C ((2 : ℚ)⁻¹ • (2 : ℚ)) * PowerSeries.X ^ 2))
        (PowerSeries.exp ℚ))) = 3 := by
    rw [hder, map_mul, hE, hF, one_mul]
  have h2 : PowerSeries.constantCoeff (PowerSeries.derivative
      (PowerSeries.derivative (PowerSeries.subst
        (PowerSeries.C (3 : ℚ) * (PowerSeries.X +
          PowerSeries.C ((2 : ℚ)⁻¹ • (2 : ℚ)) * PowerSeries.X ^ 2))
        (PowerSeries.exp ℚ)))) =
      PowerSeries.coeff 2 (PowerSeries.subst
        (PowerSeries.C (3 : ℚ) * (PowerSeries.X +
          PowerSeries.C ((2 : ℚ)⁻¹ • (2 : ℚ)) * PowerSeries.X ^ 2))
        (PowerSeries.exp ℚ)) * 2 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_derivative, PowerSeries.coeff_derivative]
    simp only [Nat.cast_one, Nat.cast_zero, zero_add, one_add_one_eq_two,
      mul_one]
  have hC : PowerSeries.C (3 * 2 : ℚ) = PowerSeries.C 6 := by
    congr 1
    norm_num
  have hF' : PowerSeries.constantCoeff (PowerSeries.C (3 : ℚ) +
      PowerSeries.C 6 * PowerSeries.X) = 3 := by simp
  have hcc : PowerSeries.constantCoeff (PowerSeries.derivative
      (PowerSeries.derivative (PowerSeries.subst
        (PowerSeries.C (3 : ℚ) * (PowerSeries.X +
          PowerSeries.C ((2 : ℚ)⁻¹ • (2 : ℚ)) * PowerSeries.X ^ 2))
        (PowerSeries.exp ℚ)))) = 15 := by
    rw [hder, hdF, derivative_mul_linear, hC, map_add, map_mul, map_mul, hE,
      PowerSeries.constantCoeff_C, hF', hdYcc]
    norm_num
  have hfin : PowerSeries.coeff 2 (PowerSeries.subst
      (PowerSeries.C (3 : ℚ) * (PowerSeries.X +
        PowerSeries.C ((2 : ℚ)⁻¹ • (2 : ℚ)) * PowerSeries.X ^ 2))
      (PowerSeries.exp ℚ)) * 2 = 15 :=
    h2.symm.trans hcc
  rw [eq_div_iff (by norm_num : (2 : ℚ) ≠ 0)]
  exact hfin

end MathlibExtTest.Combinatorics.Enumerative.AssociatedStirlingEulerianInvolutionEGFQEqExp
