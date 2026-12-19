/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.CayleyHyperdeterminant
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace CayleyHyperdeterminantTest
open Matrix

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
private abbrev V := Fin 2 → ℂ
private abbrev A : Mat := !![1, 0; 0, 0]
private abbrev B : Mat := !![0, 0; 0, 1]
private abbrev C : Mat := !![0, 1; 0, 0]

private def Singular (P Q : Mat) : Prop :=
  ∃ x y z : V, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧
    let M := x 0 • P + x 1 • Q
    M *ᵥ z = 0 ∧ y ᵥ* M = 0 ∧ y ⬝ᵥ (P *ᵥ z) = 0 ∧ y ⬝ᵥ (Q *ᵥ z) = 0

-- The pencil diag(s,t) has singular members, but no singular triple: its roots are simple.
example : cayleyHyperdeterminant A B = 1 ∧ ¬ Singular A B := by
  have one : cayleyHyperdeterminant A B = 1 := by
    norm_num [cayleyHyperdeterminant, discrim, det_fin_two, A, B]
  exact ⟨one, fun h ↦ one_ne_zero (one ▸ (cayleyHyperdeterminant_eq_zero_iff_singular A B).mpr h)⟩

-- This pencil has identically zero determinant and no common nonzero right-kernel vector.
example : (∀ s t : ℂ, (s • A + t • C).det = 0) ∧
    (∀ z : V, A *ᵥ z = 0 → C *ᵥ z = 0 → z = 0) ∧ Singular A C := by
  refine ⟨fun s t ↦ by simp [det_fin_two, A, C], ?_, ?_⟩
  · intro z a c; ext i; fin_cases i
    · simpa [A, mulVec, dotProduct, Fin.sum_univ_two] using congrFun a 0
    · simpa [C, mulVec, dotProduct, Fin.sum_univ_two] using congrFun c 0
  · apply (cayleyHyperdeterminant_eq_zero_iff_singular A C).mp
    norm_num [cayleyHyperdeterminant, discrim, det_fin_two, A, C]

-- The pencil sI has a double projective root at a zero matrix, not a rank-one matrix.
example : Singular (1 : Mat) 0 := by
  apply (cayleyHyperdeterminant_eq_zero_iff_singular _ _).mp
  norm_num [cayleyHyperdeterminant, discrim]

end CayleyHyperdeterminantTest
