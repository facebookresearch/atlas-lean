/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.Specht
import Mathlib.LinearAlgebra.Matrix.Notation

open Matrix

namespace MathlibExtTest.LinearAlgebra.Matrix.Specht

-- A single unitary implements every word, not one unitary chosen separately per word.
example {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (U : unitaryGroup (Fin n) ℂ) :
    ∀ w : FreeMonoid Bool, (starWord A w).trace = (starWord (U.val * A * U.valᴴ) w).trace :=
  (unitarilySimilar_iff_trace_starWord _ _).mp ⟨U, rfl⟩

private def shift : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 0, 0, 2; 0, 0, 0]
private def witness := FreeMonoid.ofList [true, false, true, true, false, false]

-- Transposition preserves the trace of every pure power. Nevertheless, this weighted shift
-- and its transpose are distinguished by the mixed word (AA*)(A²(A*)²), of length six.
example : (∀ k : ℕ, (shift ^ k).trace = (shiftᵀ ^ k).trace) ∧
    ¬ ∃ U : unitaryGroup (Fin 3) ℂ, shiftᵀ = U.val * shift * U.valᴴ := by
  constructor
  · intro k; rw [← transpose_pow, trace_transpose]
  · rintro ⟨U, hU⟩
    have he := (unitarilySimilar_iff_trace_starWord shift shiftᵀ).mp ⟨U, hU⟩ witness
    have val (A : Matrix (Fin 3) (Fin 3) ℂ) : starWord A witness =
        A * (Aᴴ * (A * (A * (Aᴴ * Aᴴ)))) := by
      simp [witness, starWord]
    rw [val, val] at he
    norm_num [shift, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.vecMul, dotProduct, Fin.sum_univ_succ, map_ofNat] at he

end MathlibExtTest.LinearAlgebra.Matrix.Specht
