/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.SquareZeroSubspaceDimension
import Mathlib.LinearAlgebra.Matrix.Notation

open Matrix Module

namespace MathlibExtTest.LinearAlgebra.Matrix.SquareZeroSubspaceDimension

-- For odd order both rounding directions matter: the 2-by-3 corner attains six, whereas
-- every seven-dimensional space contains a matrix with nonzero square.
example (V : Submodule ℂ (Matrix (Fin 5) (Fin 5) ℂ)) (hv : 7 ≤ finrank ℂ V) :
    finrank ℂ (balancedSquareZeroCorner 5) = 6 ∧ ∃ M ∈ V, M ^ 2 ≠ 0 := by
  refine ⟨(balancedSquareZeroCorner_attains 5).1, ?_⟩
  by_contra! h
  have hb := (isGreatest_finrank_squareZero_subspace 5).2 ⟨V, h, rfl⟩
  change finrank ℂ V ≤ 6 at hb
  omega

-- Pointwise square zero does not mean all products vanish. These two generators model
-- multiplication by two exterior generators, and their product sends e₀ to e₃.
example : let M (s t : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
      !![0, 0, 0, 0; s, 0, 0, 0; t, 0, 0, 0; 0, -t, s, 0]
    (∀ s t : ℂ, (s • M 1 0 + t • M 0 1) ^ 2 = 0) ∧ (M 1 0 * M 0 1) 3 0 = 1 := by
  intro M
  have lin (s t : ℂ) : s • M 1 0 + t • M 0 1 = M s t := by
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [M]
  constructor
  · intro s t; rw [lin, sq]
    apply Matrix.ext; intro i j; rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ]
    ring
  · simp [M, Matrix.mul_apply, Fin.sum_univ_succ]

end MathlibExtTest.LinearAlgebra.Matrix.SquareZeroSubspaceDimension
