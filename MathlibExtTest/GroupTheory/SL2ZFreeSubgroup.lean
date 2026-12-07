/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SL2ZFreeSubgroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the free subgroup of `SL(2, ℤ)`

The matrix entries distinguish the order and orientation of the two generators. Negative and
positive actions check the coefficient and sign, and the subgroup assertions exercise the
construction through an ordinary import.
-/

open scoped MatrixGroups

namespace MathlibExtTest.GroupTheory.SL2ZFreeSubgroup

open MathlibExt.GroupTheory.SL2ZFreeSubgroup

example : (↑(shearMap (FreeGroup.of 0)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 2; 0, 1] := by
  rw [shearMap_of]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [generators, Matrix.SpecialLinearGroup.transvection_coe, Matrix.one_apply,
      Matrix.single_apply]

example : (↑(shearMap (FreeGroup.of 1)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; 2, 1] := by
  rw [shearMap_of]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [generators, Matrix.SpecialLinearGroup.transvection_coe, Matrix.one_apply,
      Matrix.single_apply]

example : (generators 0)⁻¹ • (![3, 4] : Fin 2 → ℤ) = ![-5, 4] := by
  change (Matrix.SpecialLinearGroup.transvection (show (0 : Fin 2) ≠ 1 by decide) (2 : ℤ))⁻¹ •
    (![3, 4] : Fin 2 → ℤ) = ![-5, 4]
  rw [Matrix.SpecialLinearGroup.transvection_inv]
  ext i
  fin_cases i <;>
    norm_num [Matrix.SpecialLinearGroup.smul_def, Matrix.SpecialLinearGroup.transvection_coe,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_apply, Matrix.single_apply]

example : generators 1 • (![3, -4] : Fin 2 → ℤ) = ![3, 2] := by
  ext i
  fin_cases i <;>
    norm_num [generators, Matrix.SpecialLinearGroup.smul_def,
      Matrix.SpecialLinearGroup.transvection_coe, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.one_apply, Matrix.single_apply]

example : generators 0 ∈ shearSubgroup := by
  rw [shearSubgroup_eq_closure]
  exact Subgroup.subset_closure ⟨0, rfl⟩

example : Nonempty (FreeGroup (Fin 2) ≃* shearSubgroup) := ⟨freeGroupEquivShearSubgroup⟩

end MathlibExtTest.GroupTheory.SL2ZFreeSubgroup
