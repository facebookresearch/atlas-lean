/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.TensorProduct.PiFiniteRestriction

/-!
The factors are integer tuples of increasing length, indexed by all natural numbers.
Two selected coordinates of the comparison are evaluated using the inverse finite
comparison and the tensor map, and an unselected coordinate reads zero.
-/

open scoped TensorProduct
open TensorProduct

noncomputable section

namespace PiFiniteRestrictionTests

private abbrev M (i : ℕ) := Fin (i + 1) → ℤ
private def labels : Finset ℕ := {1, 4}
private def first : labels := ⟨1, by decide⟩
private def second : labels := ⟨4, by decide⟩
private def values (i : labels) : M i := fun k ↦ if i.val = 1 then 2 + k.val else -3 - k.val
private def finiteData : (i : labels) → ℤ ⊗[ℤ] M i :=
  fun i ↦ (1 : ℤ) ⊗ₜ[ℤ] values i

private abbrev lift := piRightHomFiniteSection ℤ ℤ ℤ M labels
private abbrev compare := piRightHom ℤ ℤ ℤ M
private abbrev read (i : ℕ) (x : ℤ ⊗[ℤ] M i) : M i := TensorProduct.lid ℤ (M i) x

/-- Compute the actual tensor from the native finite inverse on pure tensors. -/
private theorem lift_literal : lift finiteData =
    (1 : ℤ) ⊗ₜ[ℤ] finsetPiExtendZero ℤ M labels values := by
  classical
  unfold lift piRightHomFiniteSection finiteData
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, piRight_symm_apply,
    AlgebraTensorModule.map_tmul, LinearMap.id_apply]

private theorem first_value : finsetPiExtendZero ℤ M labels values 1 = values first := by
  classical
  have h : 1 ∈ labels := first.property
  simp only [finsetPiExtendZero, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_left h]
  rfl

private theorem second_value : finsetPiExtendZero ℤ M labels values 4 = values second := by
  classical
  have h : 4 ∈ labels := second.property
  simp only [finsetPiExtendZero, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_left h]
  rfl

example : read 1 (piRightHomRestrict ℤ ℤ ℤ M labels (lift finiteData) first) ⟨1, by decide⟩ =
    3 := by
  change read 1 (compare (lift finiteData) 1) ⟨1, by decide⟩ = 3
  rw [lift_literal, piRightHom_tmul]
  change read 1 ((1 : ℤ) ⊗ₜ[ℤ] finsetPiExtendZero ℤ M labels values 1) ⟨1, by decide⟩ = 3
  rw [first_value]
  change (1 : ℤ) • values first ⟨1, by decide⟩ = 3
  rw [one_smul]
  rfl

example : read 4 (piRightHomRestrict ℤ ℤ ℤ M labels (lift finiteData) second) ⟨2, by decide⟩ =
    -5 := by
  change read 4 (compare (lift finiteData) 4) ⟨2, by decide⟩ = -5
  rw [lift_literal, piRightHom_tmul]
  change read 4 ((1 : ℤ) ⊗ₜ[ℤ] finsetPiExtendZero ℤ M labels values 4) ⟨2, by decide⟩ = -5
  rw [second_value]
  change (1 : ℤ) • values second ⟨2, by decide⟩ = -5
  rw [one_smul]
  rfl

example : compare (lift finiteData) 2 = 0 := by
  classical
  have h : 2 ∉ labels := by decide
  rw [lift_literal, piRightHom_tmul]
  change (1 : ℤ) ⊗ₜ[ℤ] finsetPiExtendZero ℤ M labels values 2 = 0
  simp only [finsetPiExtendZero, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_right h,
    TensorProduct.tmul_zero]

example : piRightHomRestrict ℤ ℤ ℤ M labels (lift finiteData) = finiteData :=
  DFunLike.congr_fun (piRightHomRestrict_comp_finiteSection ℤ ℤ ℤ M labels) finiteData

#print axioms piRightHomRestrict_comp_finiteSection
#print axioms piRightHom_comp_finiteSection
#print axioms denseRange_piRightHom

end PiFiniteRestrictionTests
