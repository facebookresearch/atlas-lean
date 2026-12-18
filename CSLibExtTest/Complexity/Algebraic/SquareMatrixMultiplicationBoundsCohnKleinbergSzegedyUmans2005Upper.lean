/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.Algebraic.SquareMatrixMultiplicationBoundsCohnKleinbergSzegedyUmans2005Upper
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for the Cohn–Kleinberg–Szegedy–Umans bound
-/

open Cslib.Complexity.Algebraic
open Cslib.Complexity.Algebraic.SquareMatrixMultiplicationBoundsWanted

example : squareMatrixMultiplicationCircuitExponent (ZMod 2) ≤
    ENNReal.ofReal ((241 : ℝ) / 100) :=
  cohnKleinbergSzegedyUmans2005Upper (ZMod 2)

example : MatrixMultiplicationExponent.matrixMultiplicationExponent ℚ ≤
    ENNReal.ofReal ((241 : ℝ) / 100) := by
  rw [← squareOperationRankBridge ℚ]
  exact cohnKleinbergSzegedyUmans2005Upper ℚ
