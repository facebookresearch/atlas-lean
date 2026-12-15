/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.GenEigenChain

/-!
# Tests for chains of generalized eigenvectors

A chain of length one is the generating vector alone, and the chain of length two of the
nilpotent matrix `!![0, 1; 0, 0]` ending at the second basis vector is the first basis vector
followed by it.
-/

open Matrix MathlibExt.LinearAlgebra.GenEigenChain

/-- A chain of length one consists of its generating vector alone. -/
example (A : Matrix (Fin 2) (Fin 2) ℚ) (μ : ℚ) (w : Fin 2 → ℚ) :
    genEigenChain A μ 1 w ⟨0, Nat.one_pos⟩ = w :=
  genEigenChain_last A μ Nat.one_pos w

private def shift : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 0, 0]

/-- The square of the shift matrix kills every vector. -/
example (w : Fin 2 → ℚ) : (shift ^ 2).mulVec w = 0 := by
  have : shift ^ 2 = 0 := by
    rw [pow_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [shift, Matrix.mul_apply, Fin.sum_univ_succ]
  rw [this, zero_mulVec]

/-- The chain of length two of the shift matrix at the eigenvalue zero, ending at the second
basis vector, is the first basis vector followed by the second. -/
example : genEigenChain shift 0 2 ![0, 1] ⟨0, by norm_num⟩ = ![1, 0] := by
  ext i
  fin_cases i <;>
    simp [genEigenChain, shift, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

example : genEigenChain shift 0 2 ![0, 1] ⟨1, by norm_num⟩ = ![0, 1] :=
  genEigenChain_last shift 0 (by norm_num) ![0, 1]
