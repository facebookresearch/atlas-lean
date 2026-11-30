/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.RankinLocalFactor

open MetaMathlibExt.RankinLocalFactor

-- At `t = 0` the inequality reads `0 ≤ log 1`.
example (α β : ℂ) : ‖α + β‖ ^ 2 * 0 + Real.log (1 - ‖α * β‖ ^ 2 * 0 ^ 2) ≤ 0 := by
  simp
