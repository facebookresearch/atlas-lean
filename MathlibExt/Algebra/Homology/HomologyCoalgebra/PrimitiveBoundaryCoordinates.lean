/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologyCoalgebra.PrimitiveBoundaryObstruction

/-!
# Coordinates of the primitive dg example

The degree-zero maps y and z and the degree-one map e are primitive:
δ(y) = δ(z) = δ(e) = 0.
For the degree-zero vector x, the primitive-equation value is y ⊗ z
and d(x) = e. The y ⊗ z coordinate detects this nonzero value as one.
Thus x is not primitive, while [e] survives in H¹(ker δ) and vanishes
in the ambient homology and under H¹(ker δ) ⟶ ker(H¹δ).

These equalities are in the dg coalgebra and its kernel complex.
No homology-coalgebra identification or Künneth comparison is assumed.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace HomologicalComplex.HomologyCoalgebra.PrimitiveBoundaryExample

local notation "MC" => ModuleCat.{0} ℤ
local notation "U" => unitComplex
local notation "K" => object

/-- The y point is primitive in the dg coalgebra. -/
theorem y_primitive : y ≫ ComonObj.primitiveEquation K g = 0 := by
  have h : y ≫ equationQuotient = 0 := by
    apply biprod.hom_ext <;> simp [equationQuotient, Preadditive.comp_neg]
  rw [primitiveEquation_factor, ← Category.assoc, h, zero_comp]

/-- The z point is primitive in the dg coalgebra. -/
theorem z_primitive : z ≫ ComonObj.primitiveEquation K g = 0 := by
  have h : z ≫ equationQuotient = 0 := by
    apply biprod.hom_ext <;> simp [equationQuotient, Preadditive.comp_neg]
  rw [primitiveEquation_factor, ← Category.assoc, h, zero_comp]

/-- The y ⊗ z correction as a cochain map. -/
def yzCorrection : U ⟶ K ⊗ K := (λ_ U).inv ≫ (y ⊗ₘ z)

/-- The tensor-coordinate functional evaluates the y ⊗ z correction to one. -/
@[reassoc (attr := simp)]
theorem yzCorrection_coordinate : yzCorrection ≫ wordTensorCoordinate = 𝟙 U := by
  rw [yzCorrection, wordTensorCoordinate, tensorHom_comp_tensorHom_assoc,
    y_yFunctional, z_zFunctional]
  simp

/-- The primitive-equation map sends the degree-zero vector x to y ⊗ z. -/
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

/-- The y ⊗ z coordinate of δ(x) is one. -/
theorem x_primitiveEquation_coordinate :
    xVector ≫ (ComonObj.primitiveEquation K g).f 0 ≫ wordTensorCoordinate.f 0 ≫
      unitZeroIso.hom = 𝟙 (𝟙_ MC) := by
  rw [x_primitiveEquation, Category.assoc, ← HomologicalComplex.comp_f,
    yzCorrection_coordinate, HomologicalComplex.id_f, Category.id_comp, Iso.inv_hom_id]

/-- The x vector is not in the primitive subcomplex. -/
theorem x_not_primitive : xVector ≫ (ComonObj.primitiveEquation K g).f 0 ≠ 0 := by
  intro h
  have hs := x_primitiveEquation_coordinate
  rw [← Category.assoc, ← Category.assoc, h, zero_comp, zero_comp] at hs
  have hv := congrArg (fun f : 𝟙_ MC ⟶ 𝟙_ MC => f (1 : ℤ)) hs
  norm_num at hv

/-- The nonzero class of e in H¹(ker δ) has detector coordinate one. -/
theorem primitive_e_survives : primitiveClass ≠ 0 ∧
    (singleObjHomologySelfIso (ComplexShape.up ℤ) 1 (𝟙_ MC)).hom
      (homologyMap primitiveDetector 1 primitiveClass) = (1 : ℤ) :=
  ⟨primitiveClass_ne_zero, primitiveClass_coordinate⟩

/-- The class of e vanishes in ambient homology and under the canonical kernel comparison. -/
theorem primitive_e_dies_in_original : homologyMap primitiveι 1 primitiveClass = 0 ∧
    homologyKernelComparison (ComonObj.primitiveEquation K g) 1 primitiveClass = 0 :=
  ⟨primitiveClass_original_zero, primitiveClass_comparison_zero⟩

end HomologicalComplex.HomologyCoalgebra.PrimitiveBoundaryExample
