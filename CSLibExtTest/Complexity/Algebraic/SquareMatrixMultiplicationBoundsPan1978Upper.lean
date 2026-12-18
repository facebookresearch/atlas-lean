/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.Algebraic.SquareMatrixMultiplicationBoundsPan1978Upper
import Mathlib.Algebra.Field.ZMod

/-! # Tests for Pan's square exponent bound -/

open Cslib.Complexity.Algebraic Cslib.Complexity.Algebraic.SquareMatrixMultiplicationBoundsWanted

example :
    squareMatrixMultiplicationCircuitExponent ℚ ≤ ENNReal.ofReal (Real.log 143640 / Real.log 70) :=
  pan1978Upper ℚ

example :
    squareMatrixMultiplicationCircuitExponent (ZMod 2) ≤
      ENNReal.ofReal (Real.log 143640 / Real.log 70) :=
  pan1978Upper (ZMod 2)
