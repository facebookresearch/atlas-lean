/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.SplitsDerivative
import Mathlib.Tactic.ComputeDegree

open Polynomial MetaMathlibExt

namespace MathlibExtTest.Algebra.Polynomial.SplitsDerivative

-- `(X - 1) (X - 2)` splits over `ℝ`, so its derivative `2 X - 3` does too.
example : (derivative ((X - C 1) * (X - C 2) : ℝ[X])).Splits :=
  splits_derivative ((Splits.X_sub_C 1).mul (Splits.X_sub_C 2))

-- The derivative of a split polynomial of degree three splits.
example : (derivative ((X - C 1) * (X - C 2) * (X - C 3) : ℝ[X])).Splits :=
  splits_derivative (((Splits.X_sub_C 1).mul (Splits.X_sub_C 2)).mul (Splits.X_sub_C 3))

end MathlibExtTest.Algebra.Polynomial.SplitsDerivative
