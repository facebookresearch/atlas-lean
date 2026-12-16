/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.RealSimilarity

/-! Tests for descent of similarity of real matrices. -/

open WantedExt.LinearAlgebra.RealJordanFormWanted

-- Supply an invertible complex conjugating matrix in the usual conjugation notation.
example {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (P : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (h : A.map Complex.ofRealHom = P.val * B.map Complex.ofRealHom * (P⁻¹).val) :
    ∃ Q : (Matrix (Fin n) (Fin n) ℝ)ˣ, A * Q.val = Q.val * B := by
  apply real_similarity_of_complex_similarity A B
  exact ⟨P, by rw [h, mul_assoc, P.inv_mul, mul_one]⟩

-- Even the empty matrices need no nonemptiness assumption on the index type.
example (A B : Matrix (Fin 0) (Fin 0) ℝ) :
    ∃ Q : (Matrix (Fin 0) (Fin 0) ℝ)ˣ, A * Q.val = Q.val * B :=
  real_similarity_of_complex_similarity A B ⟨1, Subsingleton.elim _ _⟩
