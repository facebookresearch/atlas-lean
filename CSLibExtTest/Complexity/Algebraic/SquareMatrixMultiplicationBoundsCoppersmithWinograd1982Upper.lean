/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.Algebraic.SquareMatrixMultiplicationBoundsCoppersmithWinograd1982Upper
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for the Coppersmith–Winograd bound

The examples instantiate the upper bound over the rationals and the two-element field.
-/

namespace Cslib.Complexity.Algebraic.SquareMatrixMultiplicationBoundsWanted

open Cslib.Complexity.Algebraic

example :
    squareMatrixMultiplicationCircuitExponent ℚ < ENNReal.ofReal ((5 : ℝ) / 2) := by
  apply (coppersmithWinograd1982Upper ℚ).trans_lt
  apply (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr
  norm_num

example :
    2 ≤ squareMatrixMultiplicationCircuitExponent (ZMod 2) ∧
      squareMatrixMultiplicationCircuitExponent (ZMod 2) ≤
        ENNReal.ofReal ((2495548 : ℝ) / 1000000) :=
  ⟨two_le_squareMatrixMultiplicationCircuitExponent (ZMod 2),
    coppersmithWinograd1982Upper (ZMod 2)⟩

end Cslib.Complexity.Algebraic.SquareMatrixMultiplicationBoundsWanted
