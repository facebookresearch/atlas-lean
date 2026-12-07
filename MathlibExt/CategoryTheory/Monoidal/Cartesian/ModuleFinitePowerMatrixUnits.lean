/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleFinitePowerMatrix
import all MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleFinitePowerMatrix

/-! # Units of the row matrix of an internal regular module endomorphism -/

public noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped RingObj ModuleObj

namespace CategoryTheory.ModuleObjCat.FinitePower

universe u v

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R : C} [RingObj R] (Z : ModuleObjCat R) (hZ : IsTerminal Z.X)

local notation "P" => power (regular R) Z
local notation "G" => (𝟙_ C ⟶ R)

private theorem identity_matrix (n : ℕ) : toMatrix Z hZ (𝟙 (P n)) = 1 := by
  let e := matrixEquiv Z hZ n n
  have h : toMatrix Z hZ (e.symm 1) = 1 := e.apply_symm_apply 1
  have mul := toMatrix_comp Z hZ (e.symm 1) (𝟙 (P n))
  rw [Category.comp_id, h, one_mul] at mul
  exact mul.symm

/-- An actual endomorphism of the chosen regular module power is an isomorphism exactly
when its row matrix is a unit in the ordinary square matrix monoid of global scalars.
The scalar ring need not be commutative. -/
theorem isIso_iff_isUnit_toMatrix {n : ℕ} (f : P n ⟶ P n) :
    IsIso f ↔ IsUnit (toMatrix Z hZ f) := by
  constructor
  · intro hf
    let _ := hf
    refine ⟨⟨toMatrix Z hZ f, toMatrix Z hZ (inv f), ?_, ?_⟩, rfl⟩
    · rw [← toMatrix_comp, IsIso.hom_inv_id, identity_matrix]
    · rw [← toMatrix_comp, IsIso.inv_hom_id, identity_matrix]
  · rintro ⟨a, ha⟩
    let e := matrixEquiv Z hZ n n
    let g := ofMatrix Z hZ (↑a⁻¹ : Matrix (Fin n) (Fin n) G)
    have hg : toMatrix Z hZ g = ↑a⁻¹ := e.apply_symm_apply _
    refine ⟨g, ?_, ?_⟩
    · apply e.injective
      change toMatrix Z hZ (f ≫ g) = toMatrix Z hZ (𝟙 (P n))
      rw [toMatrix_comp, ← ha, hg, identity_matrix]
      exact a.val_inv
    · apply e.injective
      change toMatrix Z hZ (g ≫ f) = toMatrix Z hZ (𝟙 (P n))
      rw [toMatrix_comp, ← ha, hg, identity_matrix]
      exact a.inv_val

/-- The matrix read from the actual categorical inverse is the inverse of any unit
representing the original row matrix. The formula does not use a determinant or a
choice of a matrix inverse outside the unit group. -/
theorem toMatrix_inv_eq_unit_inv {n : ℕ} (f : P n ⟶ P n) [IsIso f]
    (a : (Matrix (Fin n) (Fin n) G)ˣ) (ha : (↑a : Matrix (Fin n) (Fin n) G) = toMatrix Z hZ f) :
    toMatrix Z hZ (inv f) = ↑a⁻¹ := by
  have h : (↑a : Matrix (Fin n) (Fin n) G) * toMatrix Z hZ (inv f) = 1 := by
    rw [ha, ← toMatrix_comp, IsIso.hom_inv_id, identity_matrix]
  exact (Units.mul_eq_one_iff_inv_eq.mp h).symm

end CategoryTheory.ModuleObjCat.FinitePower
