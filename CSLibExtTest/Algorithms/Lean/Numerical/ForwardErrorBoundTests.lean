/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Numerical.ForwardErrorBound
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for the forward error bound

For the doubling map on `ℝ`, which changes by `2 |d|` under a perturbation `d`, a computed value
`2 (x + Δx)` with `|Δx| ≤ η` has forward error at most `2 η`.
-/

open Cslib.Algorithms.Lean.Numerical

namespace CSLibExtTest.Algorithms.Lean.Numerical.ForwardErrorBoundTests

example (x Δx η : ℝ) (hΔ : ‖Δx‖ ≤ η) :
    ‖2 * (x + Δx) - 2 * x‖ ≤ 2 * η :=
  (forwardError_le_condition_mul_backwardError (fun y : ℝ => 2 * y) (fun _ => 2 * (x + Δx))
    Set.univ x Δx η 2 (by norm_num) (Set.mem_univ _) rfl).1 hΔ fun d _ _ => by
      simp [mul_add, norm_mul]

end CSLibExtTest.Algorithms.Lean.Numerical.ForwardErrorBoundTests
