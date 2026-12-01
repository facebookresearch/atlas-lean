/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.RealJordanForm
import Mathlib.Tactic.NormNum

/-! Concrete tests for the real Jordan block of a length-two conjugate-pair chain. -/

namespace MathlibExtTest.LinearAlgebra.Matrix.RealJordanForm

open MathlibExt.LinearAlgebra.Matrix.RealJordanForm

-- The diagonal blocks both have the expected signs in off-diagonal entries.
example : realJordanBlock 2 2 3 (0, 0) (0, 1) = -3 := by
  norm_num [realJordanBlock_apply, complexPair]

example : realJordanBlock 2 2 3 (1, 1) (1, 0) = 3 := by
  norm_num [realJordanBlock_apply, complexPair]

-- The superdiagonal block couples matching coordinates only.
example : realJordanBlock 2 2 3 (0, 1) (1, 1) = 1 := by
  norm_num [realJordanBlock_apply, Matrix.one_apply]

example : realJordanBlock 2 2 3 (0, 0) (1, 1) = 0 := by
  norm_num [realJordanBlock_apply, Matrix.one_apply]

example : realJordanBlock 2 2 3 (1, 0) (0, 0) = 0 := by
  norm_num [realJordanBlock_apply]

end MathlibExtTest.LinearAlgebra.Matrix.RealJordanForm
