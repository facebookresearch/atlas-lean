/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all MathlibExt.Algebra.Polynomial.RealCauchyIndex
import Batteries.Tactic.Lint
import Mathlib.Tactic.NormNum

/-! # Tests for the Cauchy index of a real polynomial quotient -/

open Polynomial RealPolynomialIndex in
-- A repeated root contributes its weight's sign once, not its multiplicity.
example : cauchyIndex (X ^ 2 : ℝ[X]) ((X ^ 2 : ℝ[X]).derivative * C (-1 : ℝ)) = -1 := by
  rw [cauchyIndex_derivative_mul]
  norm_num [Polynomial.roots_pow]

#lint only unusedArguments in MathlibExt.Algebra.Polynomial.RealCauchyIndex
