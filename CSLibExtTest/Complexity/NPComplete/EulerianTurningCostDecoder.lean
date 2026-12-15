/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostDecoder

namespace CSLibExtTest.EulerianTurningCostDecoder

open Cslib.CookLevin
open MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.ClausePreparation

example : (prepareTriangleBits []).isNone = true := by decide

example : (prepareTriangleBits
    (encodeCNF [[(0, true), (1, false), (2, true), (3, false)]])).isNone = true := by decide

example : (prepareTriangleBits (encodeCNF [[(0, true)]])).isSome = true := by decide

example : (occurringVars (prepareFormula [[(2 ^ 96, true)]])).length = 3 := by decide

example : prepareFormula [[(17, true), (17, false)]] = [] := by decide

end CSLibExtTest.EulerianTurningCostDecoder
