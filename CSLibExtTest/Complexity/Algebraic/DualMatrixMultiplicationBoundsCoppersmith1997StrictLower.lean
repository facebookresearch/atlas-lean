/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.Algebraic.DualMatrixMultiplicationBoundsCoppersmith1997StrictLower
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for Coppersmith's 1997 bound on the dual exponent
-/

open Cslib.Complexity.Algebraic
open Cslib.Complexity.Algebraic.DualMatrixMultiplicationBoundsWanted

example : ENNReal.ofReal ((29462 : ℝ) / 100000) < dualCircuitExponent ℚ :=
  coppersmith1997StrictLower ℚ

example : ENNReal.ofReal ((29462 : ℝ) / 100000) < dualCircuitExponent (ZMod 2) :=
  coppersmith1997StrictLower (ZMod 2)
