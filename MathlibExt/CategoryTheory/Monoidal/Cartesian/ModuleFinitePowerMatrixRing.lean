/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleFinitePowerMatrix
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.ModulePreadditive
import all MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleFinitePowerMatrix

/-! # The row matrix ring of a finite regular internal module power -/

public noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped AddMonObj RingObj ModuleObj

namespace CategoryTheory.ModuleObjCat.FinitePower

universe u v

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R : C} [RingObj R] (Z : ModuleObjCat R) (hZ : IsTerminal Z.X)

local notation "P" => power (regular R) Z

/-- The original row matrix comparison is a ring equivalence from the opposite
endomorphism ring of the chosen power. Opposite multiplication follows categorical
composition from left to right, as does multiplication of the row matrices; addition
uses the native sum of internal module morphisms. -/
@[expose]
def endMatrixRingEquiv (n : ℕ) : (End (P n))ᵐᵒᵖ ≃+* Matrix (Fin n) (Fin n) (𝟙_ C ⟶ R) where
  toFun f := toMatrix Z hZ (MulOpposite.unop f).asHom
  invFun a := MulOpposite.op (End.of (ofMatrix Z hZ a))
  left_inv f := by
    apply MulOpposite.unop_injective
    apply End.homEquiv.injective
    exact (matrixEquiv Z hZ n n).symm_apply_apply (MulOpposite.unop f).asHom
  right_inv a := by
    exact (matrixEquiv Z hZ n n).apply_symm_apply a
  map_mul' f g := toMatrix_comp Z hZ (MulOpposite.unop f).asHom (MulOpposite.unop g).asHom
  map_add' f g := by
    change toMatrix Z hZ ((MulOpposite.unop f).asHom + (MulOpposite.unop g).asHom) = _
    apply Matrix.ext
    intro i j
    simp only [toMatrix, Matrix.of_apply, Matrix.add_apply, ModuleObjCat.hom_add, regularCoordinate]
    let p := (projection (regular R) Z n j).hom
    let b := basis Z hZ i
    let f' := (MulOpposite.unop f).asHom.hom
    let g' := (MulOpposite.unop g).asHom.hom
    calc
      b ≫ (f' + g') ≫ p = b ≫ (f' ≫ p + g' ≫ p) :=
        congrArg (fun q : (P n).X ⟶ R ↦ b ≫ q)
          (AddMonObj.add_comp f' g' (projection (regular R) Z n j).hom)
      _ = _ := AddMonObj.comp_add b (f' ≫ p) (g' ≫ p)

end CategoryTheory.ModuleObjCat.FinitePower
