/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.EvenDegreeWeightedLaguerreRealZero
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Tactic.NormNum

open Polynomial
open MathlibExt.Algebra.EvenDegreeWeightedLaguerreRealZeroAMR21Problem0019Wanted

example : ¬ evenDegreeWeightedLaguerreRealZero :=
  evenDegreeWeightedLaguerreRealZero_refuted

-- At a nonzero point the quartic and its weighted Laguerre expression have opposite signs.
example :
    let p : ℝ[X] := C (1 / 4) * X ^ 4 + (C (1 / 2) * X ^ 2 + C 1)
    p.eval 2 = 7 ∧
        ((3 : ℝ) • derivative p ^ 2 - (4 : ℝ) • (p * derivative (derivative p))).eval 2 =
          -64 := by
  dsimp only
  constructor <;> norm_num [derivative_add, derivative_C_mul_X_pow, derivative_C_mul_X,
    derivative_C, derivative_X_pow, eval_smul, smul_eq_mul]
