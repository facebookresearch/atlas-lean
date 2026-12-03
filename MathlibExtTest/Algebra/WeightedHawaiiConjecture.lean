/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.WeightedHawaiiConjecture
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Tactic.NormNum

open Polynomial MathlibExt.Algebra.WeightedHawaiiConjectureAMR21Problem0018Wanted

example : ¬ weightedHawaiiConjecture := weightedHawaiiConjecture_refuted

private noncomputable def quartic : ℝ[X] := (X ^ 2 + C 4) * (X + C 4) * (X - C 1)

private noncomputable def differential : ℝ[X] :=
  (3 : ℝ) • derivative quartic ^ 2 - (4 : ℝ) • (quartic * derivative (derivative quartic))

example : quartic.eval 0 = -16 := by
  norm_num [quartic]

example : differential.eval 0 = 432 := by
  norm_num [differential, quartic, derivative_mul, derivative_add, derivative_sub,
    derivative_X_pow, derivative_X, eval_smul, smul_eq_mul]

example : differential.eval 6 = 0 := by
  norm_num [differential, quartic, derivative_mul, derivative_add, derivative_sub,
    derivative_X_pow, derivative_X, eval_smul, smul_eq_mul]
