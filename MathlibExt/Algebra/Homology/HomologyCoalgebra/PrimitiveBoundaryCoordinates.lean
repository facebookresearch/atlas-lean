/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologyCoalgebra.PrimitiveBoundaryObstruction

/-!
# Original coordinates of the primitive dg example

The degree-zero y,z maps and the degree-one e map satisfy the actual
primitive equation. The original x vector maps to the actual y⊗z
correction, while its original differential is e. These equalities use
the actual cochain maps and native primitive kernel, with no homology
or Künneth comparison assumed.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace HomologicalComplex.HomologyCoalgebra.PrimitiveBoundaryExample

local notation "MC" => ModuleCat.{0} ℤ
local notation "U" => unitComplex
local notation "K" => object

/-- The original y point is genuinely primitive in the actual dg coalgebra. -/
theorem y_primitive : y ≫ ComonObj.primitiveEquation K g = 0 := by
  have h : y ≫ equationQuotient = 0 := by
    apply biprod.hom_ext <;> simp [equationQuotient, Preadditive.comp_neg]
  rw [primitiveEquation_factor, ← Category.assoc, h, zero_comp]

/-- The original z point is genuinely primitive in the actual dg coalgebra. -/
theorem z_primitive : z ≫ ComonObj.primitiveEquation K g = 0 := by
  have h : z ≫ equationQuotient = 0 := by
    apply biprod.hom_ext <;> simp [equationQuotient, Preadditive.comp_neg]
  rw [primitiveEquation_factor, ← Category.assoc, h, zero_comp]

/-- The actual y⊗z correction as a native complex map. -/
def yzCorrection : U ⟶ K ⊗ K := (λ_ U).inv ≫ (y ⊗ₘ z)

/-- Actual tensor coordinates detect the original y⊗z correction. -/
@[reassoc (attr := simp)]
theorem yzCorrection_coordinate : yzCorrection ≫ wordTensorCoordinate = 𝟙 U := by
  rw [yzCorrection, wordTensorCoordinate, tensorHom_comp_tensorHom_assoc,
    y_yFunctional, z_zFunctional]
  simp

/-- The original x vector has exactly the stated actual primitive-equation coordinate. -/
theorem x_primitiveEquation : xVector ≫ (ComonObj.primitiveEquation K g).f 0 =
    unitZeroIso.inv ≫ yzCorrection.f 0 := by
  have hx : xVector ≫ wordFunctional.f 0 = unitZeroIso.inv := by
    apply (cancel_mono unitZeroIso.hom).mp
    simpa only [Category.assoc, Iso.inv_hom_id] using x_word
  rw [primitiveEquation]
  simp only [HomologicalComplex.add_f_apply, HomologicalComplex.neg_f_apply,
    HomologicalComplex.comp_f, Preadditive.comp_add, Preadditive.comp_neg, Category.assoc]
  rw [← Category.assoc, x_counit, zero_comp, neg_zero, zero_add,
    ← Category.assoc, hx]
  rfl

/-- The primitive-equation coordinate of x is the actual nonzero scalar one. -/
theorem x_primitiveEquation_coordinate :
    xVector ≫ (ComonObj.primitiveEquation K g).f 0 ≫ wordTensorCoordinate.f 0 ≫
      unitZeroIso.hom = 𝟙 (𝟙_ MC) := by
  rw [x_primitiveEquation, Category.assoc, ← HomologicalComplex.comp_f,
    yzCorrection_coordinate, HomologicalComplex.id_f, Category.id_comp, Iso.inv_hom_id]

/-- The original x vector is not in the actual primitive subcomplex. -/
theorem x_not_primitive : xVector ≫ (ComonObj.primitiveEquation K g).f 0 ≠ 0 := by
  intro h
  have hs := x_primitiveEquation_coordinate
  rw [← Category.assoc, ← Category.assoc, h, zero_comp, zero_comp] at hs
  have hv := congrArg (fun f : 𝟙_ MC ⟶ 𝟙_ MC => f (1 : ℤ)) hs
  norm_num at hv

/-- The nonzero primitive e-class is detected by its original native single coordinate. -/
theorem primitive_e_survives : primitiveClass ≠ 0 ∧
    (singleObjHomologySelfIso (ComplexShape.up ℤ) 1 (𝟙_ MC)).hom
      (homologyMap primitiveDetector 1 primitiveClass) = (1 : ℤ) :=
  ⟨primitiveClass_ne_zero, primitiveClass_coordinate⟩

/-- The same actual e-class vanishes in original homology and in the genuine comparison target. -/
theorem primitive_e_dies_in_original : homologyMap primitiveι 1 primitiveClass = 0 ∧
    homologyKernelComparison (ComonObj.primitiveEquation K g) 1 primitiveClass = 0 :=
  ⟨primitiveClass_original_zero, primitiveClass_comparison_zero⟩

end HomologicalComplex.HomologyCoalgebra.PrimitiveBoundaryExample
