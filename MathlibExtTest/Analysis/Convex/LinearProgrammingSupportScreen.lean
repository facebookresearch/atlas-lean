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

-- Equality case of `joint` with `A = [2]`: slack 1 and reduced cost 5 on the selected row and
-- column; both sides equal 8.
example : let x : Fin 1 → ℝ := fun _ => 1
    let y : Fin 1 → ℝ := fun _ => 3
    let b : Fin 1 → ℝ := fun _ => 3
    let c : Fin 1 → ℝ := fun _ => 1
    1 * (∑ i ∈ ({0} : Finset (Fin 1)), y i) + 5 * (∑ j ∈ ({0} : Finset (Fin 1)), x j) ≤
        b ⬝ᵥ y - c ⬝ᵥ x ∧
      1 * (∑ i ∈ ({0} : Finset (Fin 1)), y i) + 5 * (∑ j ∈ ({0} : Finset (Fin 1)), x j) = 8 ∧
      b ⬝ᵥ y - c ⬝ᵥ x = 8 := by
  intro x y b c
  let A : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => 2
  have hAt : Aᵀ = A := rfl
  refine ⟨joint A b y c x ?_ ?_ ?_ ?_ {0} {0} 1 5 ?_ ?_, ?_, ?_⟩
  · intro j; fin_cases j; norm_num [x]
  · intro i; fin_cases i; norm_num [A, x, b, Matrix.mulVec, dotProduct]
  · intro i; fin_cases i; norm_num [y]
  · intro j; fin_cases j; rw [hAt]; norm_num [A, y, c, Matrix.mulVec, dotProduct]
  · intro i hi; fin_cases i; norm_num [A, x, b, Matrix.mulVec, dotProduct]
  · intro j hj; fin_cases j; rw [hAt]; norm_num [A, y, c, Matrix.mulVec, dotProduct]
  · norm_num [x, y]
  · norm_num [b, c, x, y, dotProduct]
