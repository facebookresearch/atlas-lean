/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.CyclicInvariantSubspaces
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Field.ZMod

namespace Matrix

open Polynomial Module

private def block : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 1; 0, 0]

-- A singular matrix with a repeated characteristic factor is genuinely cyclic.
private theorem cyclic_block : ∃ v : Fin 2 → ZMod 2,
    Function.Surjective (fun p : (ZMod 2)[X] => (aeval block.toLin' p) v) := by
  refine ⟨![0, 1], fun x => ⟨C (x 1) + C (x 0) * X, ?_⟩⟩
  funext i
  fin_cases i <;> simp [block, mul_apply_eq_comp]

private theorem charpoly_block : block.charpoly = X ^ 2 := by
  simp [block, Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]

-- The degree-one divisor X maps to the line im A; its dimension is not inferred from a tag.
example : ∃ L : Submodule (ZMod 2) (Fin 2 → ZMod 2),
    L ∈ Module.End.invtSubmodule block.toLin' ∧ finrank (ZMod 2) L = 1 ∧
      L = block.toLin'.range := by
  obtain ⟨e, he⟩ := exists_equiv_monicDivisors_invariantSubspaces block cyclic_block 1
  let g : {g : (ZMod 2)[X] // g.Monic ∧ g ∣ block.charpoly ∧ g.natDegree + 1 = 2} :=
    ⟨X, monic_X, by rw [charpoly_block, pow_two]; exact dvd_mul_right .., by simp⟩
  refine ⟨(e g).val, (e g).prop.1, (e g).prop.2, ?_⟩
  simpa only [g, aeval_X] using he g

-- Without cyclicity, the zero 2-by-2 matrix has three invariant lines over F₂, not one.
example : (Finset.univ.filter fun v : Fin 2 → ZMod 2 => v ≠ 0).card = 3 := by decide

end Matrix
