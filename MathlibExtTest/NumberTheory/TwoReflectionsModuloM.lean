/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TwoReflectionsModuloM
import Mathlib.Tactic

#print axioms MathlibExt.NumberTheory.two_reflections_modulo_m

open MathlibExt.NumberTheory

-- At `m = 3` and `m = 4`: both factors have order two, the product `A * B` has order `m`, and
-- its upper-right entry is `+1` (the product `B * A` has `-1` there).
example : ∃ A B : GL (Fin 2) (ZMod 3), orderOf A = 2 ∧ orderOf B = 2 ∧ orderOf (A * B) = 3 ∧
    ((A * B : GL (Fin 2) (ZMod 3)) : Matrix (Fin 2) (Fin 2) (ZMod 3)) 0 1 = 1 ∧
    ((B * A : GL (Fin 2) (ZMod 3)) : Matrix (Fin 2) (Fin 2) (ZMod 3)) 0 1 = -1 := by
  obtain ⟨A, B, hA, hB, oA, oB, oAB⟩ := (two_reflections_modulo_m 3 le_rfl).2
  refine ⟨A, B, oA, oB, oAB, ?_, ?_⟩ <;>
    simp [Units.val_mul, hA, hB, Matrix.mul_apply, Fin.sum_univ_two]

example : ∃ A B : GL (Fin 2) (ZMod 4), orderOf A = 2 ∧ orderOf B = 2 ∧ orderOf (A * B) = 4 ∧
    ((A * B : GL (Fin 2) (ZMod 4)) : Matrix (Fin 2) (Fin 2) (ZMod 4)) 0 1 = 1 := by
  obtain ⟨A, B, hA, hB, oA, oB, oAB⟩ := (two_reflections_modulo_m 4 (by norm_num)).2
  exact ⟨A, B, oA, oB, oAB, by simp [Units.val_mul, hA, hB, Matrix.mul_apply, Fin.sum_univ_two]⟩
