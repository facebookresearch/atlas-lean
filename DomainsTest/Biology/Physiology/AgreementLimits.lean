/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Physiology.AgreementLimits
import Mathlib.Tactic.NormNum

/-!
# Tests for the limits of agreement

Two subjects with differences `1` and `3` have estimated bias `2` and sample standard deviation
`√2`, so the limits are `2 ∓ 1.96 √2`; three equal differences `5` give zero spread and both
limits equal to `5`.
-/

namespace DomainsTest.Biology.Physiology.AgreementLimits

open MathlibExt.Biology.Physiology.AgreementLimits

example : agreementLimits ![(1 : ℝ), 3] = (2 - 1.96 * Real.sqrt 2, 2 + 1.96 * Real.sqrt 2) := by
  simp only [agreementLimits, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

example : agreementLimits ![(5 : ℝ), 5, 5] = (5, 5) := by
  simp only [agreementLimits, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  norm_num

end DomainsTest.Biology.Physiology.AgreementLimits
