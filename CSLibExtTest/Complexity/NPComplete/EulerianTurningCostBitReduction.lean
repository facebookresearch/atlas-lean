/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.EulerianTurningCostBitReduction

/-! Checks for the exceptional inputs to the canonical bitstring transformation. -/

namespace CSLibExtTest.EulerianTurningCostBitReduction

open Cslib.CookLevin MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost

example : sat3TurningCostBits [] = [] := by decide

example : sat3TurningCostBits (encodeCNF [[(0, true), (1, false), (2, true), (3, false)]]) = [] := by
  decide

example : sat3TurningCostBits (encodeCNF []) = bitEncode emptyFormulaData := by decide

example : sat3TurningCostBits (encodeCNF [[(7, true), (7, false)]]) = bitEncode emptyFormulaData := by
  decide

end CSLibExtTest.EulerianTurningCostBitReduction
