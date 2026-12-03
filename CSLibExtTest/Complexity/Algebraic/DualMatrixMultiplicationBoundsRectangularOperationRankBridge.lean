/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.DualMatrixMultiplicationBoundsRectangularOperationRankBridge
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.RatFunc.Basic

set_option autoImplicit false

namespace CSLibExtTest.Complexity.Algebraic.DualMatrixMultiplicationBoundsRectangularOperationRankBridge

open Cslib.Complexity.Algebraic
open Cslib.Complexity.Algebraic.DualMatrixMultiplicationBoundsWanted

public theorem rational_zero :
    rectangularCircuitExponent ℚ 0 =
      MatrixMultiplicationExponent.rectangularMatrixMultiplicationExponent ℚ 0 :=
  rectangularOperationRankBridge ℚ 0 le_rfl

public theorem real_square :
    squareMatrixMultiplicationCircuitExponent ℝ =
      MatrixMultiplicationExponent.rectangularMatrixMultiplicationExponent ℝ 1 :=
  rectangularOperationRankBridge ℝ 1 zero_le_one

example (k : ℝ) (hk : 0 ≤ k) : rectangularCircuitExponent ℚ k = rectangularCircuitExponent ℝ k :=
  characteristicInvariance ℚ ℝ (by simp) k hk

-- Two different infinite fields of characteristic two, at a nonsquare aspect.
example : rectangularCircuitExponent (RatFunc (ZMod 2)) 2 =
    rectangularCircuitExponent (AlgebraicClosure (ZMod 2)) 2 := by
  have : Infinite (RatFunc (ZMod 2)) :=
    Infinite.of_injective _ (RatFunc.algebraMap_injective (ZMod 2))
  apply characteristicInvariance _ _ _ 2 (by norm_num)
  exact (Algebra.ringChar_eq (ZMod 2) (RatFunc (ZMod 2))).symm.trans
    (Algebra.ringChar_eq (ZMod 2) (AlgebraicClosure (ZMod 2)))

end CSLibExtTest.Complexity.Algebraic.DualMatrixMultiplicationBoundsRectangularOperationRankBridge
