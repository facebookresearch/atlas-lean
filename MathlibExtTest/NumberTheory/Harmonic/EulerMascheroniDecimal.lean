/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Harmonic.EulerMascheroniDecimal

/-!
# Rational bounds on the Euler–Mascheroni constant: API checks
-/

@[expose] public section

#check @Real.harmonic_sub_log_add_half_sub_eulerMascheroniConstant_mem_Ioo

/-- `γ > 0.577`. -/
example : 0.577 < Real.eulerMascheroniConstant := by
  linarith [Real.eulerMascheroniConstant_mem_Ioo_decimal.1]
