/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianFixedPointFreeInvolutionEGFQEqExp

/-!
# Tests for the fixed-point-free involution generating function

At `x = 2` and `q = 3`, check the constant coefficient, two positive even
coefficients, and a positive odd coefficient.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.AssociatedStirlingEulerianFixedPointFreeInvolutionEGFQEqExp

open MetaMathlibExt PowerSeries

private theorem concrete_series :
    permExcedanceCycleEGF (IsRCyclePerm 2) (2 : ℚ) 3 =
      subst (X ^ 2) (rescale 3 (exp ℚ)) := by
  rw [fixedPointFreeInvolutionEGF_q_eq_exp, rescale_eq_subst,
    subst_comp_subst_apply (HasSubst.smul_X' (3 : ℚ)) (HasSubst.X_pow (by decide)),
    subst_smul (HasSubst.X_pow (by decide)), subst_X (HasSubst.X_pow (by decide))]
  norm_num [smul_eq_mul, smul_eq_C_mul]

example : coeff 0 (permExcedanceCycleEGF (IsRCyclePerm 2) (2 : ℚ) 3) = 1 := by
  rw [concrete_series, coeff_subst_X_pow (by decide)]
  norm_num [coeff_rescale, coeff_exp]

example : coeff 2 (permExcedanceCycleEGF (IsRCyclePerm 2) (2 : ℚ) 3) = 3 := by
  rw [concrete_series, coeff_subst_X_pow (by decide)]
  norm_num [coeff_rescale, coeff_exp]

example : coeff 4 (permExcedanceCycleEGF (IsRCyclePerm 2) (2 : ℚ) 3) = 9 / 2 := by
  rw [concrete_series, coeff_subst_X_pow (by decide)]
  norm_num [coeff_rescale, coeff_exp, Nat.factorial]

example : coeff 3 (permExcedanceCycleEGF (IsRCyclePerm 2) (2 : ℚ) 3) = 0 := by
  rw [concrete_series, coeff_subst_X_pow (by decide)]
  norm_num

end MathlibExtTest.Combinatorics.Enumerative.AssociatedStirlingEulerianFixedPointFreeInvolutionEGFQEqExp
