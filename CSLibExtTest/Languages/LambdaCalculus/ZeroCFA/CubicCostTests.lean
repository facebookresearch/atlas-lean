/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Languages.LambdaCalculus.ZeroCFA.CubicCost

/-! # Tests for the charged cubic solver -/

open Cslib.Languages.LambdaCalculus.ZeroCFA

-- An empty constraint list mentions no tokens and no variables.
example : CubicCost.tokens ([] : List (Constraint ℕ ℕ)) = ∅ := by
  simp [CubicCost.tokens]

example : CubicCost.vars ([] : List (Constraint ℕ ℕ)) = ∅ := by
  simp [CubicCost.vars]

-- The single constraint `0 ∈ x₁` mentions the token `0`.
example : CubicCost.tokens [Constraint.mem (0 : ℕ) (1 : ℕ)] = {0} := by
  simp [CubicCost.tokens]

-- On the empty list the solver is only initialized, for charge `1`.
example : (CubicCost.run ([] : List (Constraint ℕ ℕ))).2 = 1 := by
  simp [CubicCost.run, CubicCost.fold, CubicCost.tokens, CubicCost.vars]
