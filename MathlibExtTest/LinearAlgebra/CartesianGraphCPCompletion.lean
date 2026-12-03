/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import MathlibExt.LinearAlgebra.CartesianGraphCPCompletion

/-! # Checks for CP vectorization, masking and nonnegative feasibility -/

open CartesianGraphCPCompletion

-- The vertex stores the axes in reverse factor order, and both rank components contribute.
example : fit (p := 2) (y := 2) (x := 3) (r := 2)
    (fun a k => (a.val : ℝ) + k.val + 1) (fun b k => (b.val : ℝ) + k.val + 2)
    (fun c k => (c.val : ℝ) + k.val + 3) (2, 0, 1) = 74 := by
  norm_num [fit, Fin.sum_univ_two]

-- A large discrepancy outside the mask contributes nothing; the half factor is observable.
example : dataLoss (p := 1) (y := 1) (x := 2) {(0, 0, 0)}
    (fun u => if u.1 = 0 then 3 else 100) (fun _ => 1) = 2 := by
  norm_num [dataLoss]

-- Even a factor invisible to the objective is not feasible if it has a negative entry.
example : ¬ IsSolution (p := 1) (y := 1) (x := 1) (r := 1) ⊥ ∅ (fun _ => 0)
    ⟨0, by norm_num⟩ (fun _ _ => -1) 0 0 := by
  intro h
  have hentry : (0 : ℝ) ≤ -1 := h.1.1 0 0
  norm_num at hentry
