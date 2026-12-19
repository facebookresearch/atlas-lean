/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.SylvesterBorderedMinors
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

namespace SylvesterBorderedMinorsTest
open Matrix

private lemma scalar_entry {R ι κ : Type*} [CommRing R] (A : Matrix (Fin 1) (Fin 1) R)
    (U : Matrix (Fin 1) κ R) (V : Matrix ι (Fin 1) R) (D : Matrix ι κ R) (i : ι) (j : κ) :
    borderedMinorMatrix A U V D i j = A 0 0 * D i j - U 0 j * V i 0 := by
  unfold borderedMinorMatrix; rw [of_apply, det_fin_two]; rfl

-- With an empty common block each bordered minor consists only of its corner entry.
example {R ι κ : Type*} [CommRing R] (A : Matrix (Fin 0) (Fin 0) R)
    (U : Matrix (Fin 0) κ R) (V : Matrix ι (Fin 0) R) (D : Matrix ι κ R) :
    borderedMinorMatrix A U V D = D := by
  ext i j; unfold borderedMinorMatrix; rw [of_apply, det_fin_one]; rfl

-- A single border gives the full determinant, with no factor of det A, even if det A = 0.
example {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (U : Matrix (Fin n) (Fin 1) R) (V : Matrix (Fin 1) (Fin n) R) (D : Matrix (Fin 1) (Fin 1) R) :
    borderedMinorMatrix A U V D 0 0 = (fromBlocks A U V D).det := by
  simpa [det_fin_one] using det_borderedMinorMatrix A U V D

-- In ℤ/6 the common block has determinant 2, annihilated by the nonzero element 3.
-- Here the bordered matrix has determinant 2, not zero: the theorem does not cancel 2 in ℤ/6.
example : let A : Matrix (Fin 1) (Fin 1) (ZMod 6) := !![2]
    let U : Matrix (Fin 1) (Fin 2) (ZMod 6) := !![1, 0]
    let V : Matrix (Fin 2) (Fin 1) (ZMod 6) := !![1; 0]
    let D : Matrix (Fin 2) (Fin 2) (ZMod 6) := 1
    (3 : ZMod 6) ≠ 0 ∧ 3 * A.det = 0 ∧ (borderedMinorMatrix A U V D).det = 2 ∧
      (borderedMinorMatrix A U V D).det = 2 * (fromBlocks A U V D).det := by
  dsimp only; refine ⟨by decide, ?_, ?_, ?_⟩
  · rw [det_fin_one]; decide
  · rw [det_fin_two]; simp only [scalar_entry]; decide
  · simpa using det_borderedMinorMatrix (R := ZMod 6)
      !![2] !![1, 0] !![1; 0] (1 : Matrix (Fin 2) (Fin 2) (ZMod 6))

-- Three borders are beyond Desnanot–Jacobi. The nine bordered minors form 6I−J,
-- with diagonal entries 5 and off-diagonal entries −1, so their determinant is 108.
example : let A : Matrix (Fin 1) (Fin 1) ℤ := !![3]
    let U : Matrix (Fin 1) (Fin 3) ℤ := of fun _ _ ↦ 1
    let V : Matrix (Fin 3) (Fin 1) ℤ := of fun _ _ ↦ 1
    let D : Matrix (Fin 3) (Fin 3) ℤ := 2 • (1 : Matrix (Fin 3) (Fin 3) ℤ)
    (borderedMinorMatrix A U V D).det = 108 ∧ (fromBlocks A U V D).det = 12 := by
  intro A U V D
  have h : borderedMinorMatrix A U V D = !![5, -1, -1; -1, 5, -1; -1, -1, 5] := by
    ext i j; rw [scalar_entry]; fin_cases i <;> fin_cases j <;> decide
  have val : (borderedMinorMatrix A U V D).det = 108 := by rw [h, det_fin_three]; decide
  have eq := det_borderedMinorMatrix A U V D
  rw [val, show A.det = 3 by simp [A]] at eq
  norm_num at eq; exact ⟨val, by omega⟩

end SylvesterBorderedMinorsTest
