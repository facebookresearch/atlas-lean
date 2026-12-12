/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.LinearProgrammingSupportScreen
import Mathlib.Tactic

open MathlibExt.Analysis.Convex.ResidualSupport
open scoped Matrix

example : let A : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => 2
    let x : Fin 1 → ℝ := fun _ => 1
    let y : Fin 1 → ℝ := fun _ => 3
    (Aᵀ *ᵥ y) 0 - (1 : ℝ) = 5 ∧ (A *ᵥ x) 0 = 2 := by
  intro A x y; rw [show Aᵀ = A from rfl]; norm_num [A, x, y, Matrix.mulVec, dotProduct]
