/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


-- Author: @toskua, Codex

module

public import MathlibExt.AlgebraicTopology.ModelCategory.DerivedTensorSourceComputation
public import MathlibExt.AlgebraicTopology.ModelCategory.DerivedCofibrantExt
public import Mathlib.CategoryTheory.Monoidal.Multifunctor

/-!
# Monoidal coherence of the chosen Q-derived tensor

The canonical weak localization `Ho` carries the tensor, associator and unitors constructed from
supplied replacement `Data`, its `Q,q`, the tensor criteria and the weak projection `π`. Neither
`R,r` nor a PP, Brown or closed-structure hypothesis is used on this generic route.

Ordinary computation on cofibrant representatives and the projected Q-counit naturality prove
the pentagon and triangle on every homotopy object. The resulting `MonoidalHo.monoidalCategory`
is a monoidal structure only; symmetry and internal-Hom closedness require separate
constructions and hypotheses.

Model-category motivation: Hovey, *Model Categories*, Theorem 4.3.2.
-/


@[expose] public section

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u v

open CategoryTheory Limits MonoidalCategory MorphismProperty Functor
open scoped MonoidalClosed

namespace HomotopicalAlgebra.DerivedTensorSource

variable {C : Type u} [Category.{v} C] [ModelCategory C]

local notation "Ho" => MorphismProperty.Localization (weakEquivalences C)
local notation "π" => MorphismProperty.Q (weakEquivalences C)

namespace MonoidalHo

variable [MonoidalCategory C] [TensorCriteria C]

/-- The tensor, associator and unitors already constructed from `Q,q,π` and the supplied tensor
criteria form the monoidal data fields; the coherence equations are proved separately. -/
@[instance_reducible]
def monoidalStruct (d : GeneratedFunctorialReplacements.Data (C := C)) :
    MonoidalCategoryStruct (Ho) where
  tensorObj X Y := ((tensor d).obj X).obj Y
  whiskerLeft X _ _ f := ((tensor d).obj X).map f
  whiskerRight f Y := ((tensor d).map f).app Y
  tensorUnit := (π).obj (𝟙_ C)
  associator X Y Z := (((derivedAssociator d).app X).app Y).app Z
  leftUnitor X := (derivedLeftUnitor d).app X
  rightUnitor X := (derivedRightUnitor d).app X

variable (d : GeneratedFunctorialReplacements.Data (C := C))

/-- The tensor-cofibrancy field of the supplied `TensorCriteria` gives cofibrancy of a tensor
when both inputs are cofibrant. -/
local instance tensorCofibrant {X Y : C} [IsCofibrant X] [IsCofibrant Y] : IsCofibrant (X ⊗ Y) :=
  TensorCriteria.isCofibrant_tensorObj (inferInstance : TensorCriteria C) X Y

include d

/-- Under tensor criteria and supplied replacement data, two cofibrant original inputs have the
ordinary computation isomorphism in `Ho`, formed from their original Q-counit tensor after
projection. -/
def μ (X Y : C) [IsCofibrant X] [IsCofibrant Y] :
    letI : MonoidalCategoryStruct Ho := monoidalStruct d
    (π).obj X ⊗ (π).obj Y ≅ (π).obj (X ⊗ Y) := by
  let _ : MonoidalCategoryStruct Ho := monoidalStruct d
  exact cofibrantComparison d X Y

@[reassoc]
theorem whiskerLeft_comp (X : Ho) {Y Z E : Ho} (f : Y ⟶ Z) (g : Z ⟶ E) :
    letI : MonoidalCategoryStruct Ho := monoidalStruct d
    X ◁ (f ≫ g) = X ◁ f ≫ X ◁ g := by
  let _ : MonoidalCategoryStruct Ho := monoidalStruct d
  exact ((tensor d).obj X).map_comp f g

@[reassoc]
theorem comp_whiskerRight {X Y Z : Ho} (f : X ⟶ Y) (g : Y ⟶ Z) (E : Ho) :
    letI : MonoidalCategoryStruct Ho := monoidalStruct d
    (f ≫ g) ▷ E = f ▷ E ≫ g ▷ E := by
  let _ : MonoidalCategoryStruct Ho := monoidalStruct d
  change ((tensor d).map (f ≫ g)).app E = _
  rw [CategoryTheory.Functor.map_comp, NatTrans.comp_app]
  rfl

theorem whiskerLeft_id (X Y : Ho) :
    letI : MonoidalCategoryStruct Ho := monoidalStruct d
    X ◁ 𝟙 Y = 𝟙 (X ⊗ Y) := by
  let _ : MonoidalCategoryStruct Ho := monoidalStruct d
  exact ((tensor d).obj X).map_id Y

theorem id_whiskerRight (X Y : Ho) :
    letI : MonoidalCategoryStruct Ho := monoidalStruct d
    𝟙 X ▷ Y = 𝟙 (X ⊗ Y) := by
  let _ : MonoidalCategoryStruct Ho := monoidalStruct d
  change ((tensor d).map (𝟙 X)).app Y = _
  rw [CategoryTheory.Functor.map_id, NatTrans.id_app]
  rfl

theorem tensorHom_id {X Y : Ho} (f : X ⟶ Y) (Z : Ho) :
    letI : MonoidalCategoryStruct Ho := monoidalStruct d
    f ⊗ₘ 𝟙 Z = f ▷ Z := by
  let _ : MonoidalCategoryStruct Ho := monoidalStruct d
  change ((tensor d).map f).app Z ≫ ((tensor d).obj Y).map (𝟙 Z) = _
  rw [CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

theorem id_tensorHom (X : Ho) {Y Z : Ho} (f : Y ⟶ Z) :
    letI : MonoidalCategoryStruct Ho := monoidalStruct d
    𝟙 X ⊗ₘ f = X ◁ f := by
  let _ : MonoidalCategoryStruct Ho := monoidalStruct d
  change ((tensor d).map (𝟙 X)).app Y ≫ ((tensor d).obj X).map f = _
  rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
  rfl

@[reassoc]
theorem whisker_exchange {X X' Y Y' : Ho} (f : X ⟶ X') (g : Y ⟶ Y') :
    letI : MonoidalCategoryStruct Ho := monoidalStruct d
    X ◁ g ≫ f ▷ Y' = f ▷ Y ≫ X' ◁ g := by
  let _ : MonoidalCategoryStruct Ho := monoidalStruct d
  exact ((tensor d).map f).naturality g

@[reassoc]
theorem associator_naturality_left {X X' : Ho} (f : X ⟶ X') (Y Z : Ho) :
    letI : MonoidalCategoryStruct Ho := monoidalStruct d
    (f ▷ Y) ▷ Z ≫ (α_ X' Y Z).hom = (α_ X Y Z).hom ≫ f ▷ (Y ⊗ Z) := by
  let _ : MonoidalCategoryStruct Ho := monoidalStruct d
  exact NatTrans.congr_app (NatTrans.congr_app ((derivedAssociator d).hom.naturality f) Y) Z

@[reassoc]
theorem associator_naturality_middle (X : Ho) {Y Y' : Ho}
    (f : Y ⟶ Y') (Z : Ho) :
    letI : MonoidalCategoryStruct Ho := monoidalStruct d
    (X ◁ f) ▷ Z ≫ (α_ X Y' Z).hom = (α_ X Y Z).hom ≫ X ◁ (f ▷ Z) := by
  let _ : MonoidalCategoryStruct Ho := monoidalStruct d
  exact NatTrans.congr_app (((derivedAssociator d).hom.app X).naturality f) Z

@[reassoc]
theorem associator_naturality_right (X Y : Ho) {Z Z' : Ho} (f : Z ⟶ Z') :
    letI : MonoidalCategoryStruct Ho := monoidalStruct d
    (X ⊗ Y) ◁ f ≫ (α_ X Y Z').hom = (α_ X Y Z).hom ≫ X ◁ (Y ◁ f) := by
  let _ : MonoidalCategoryStruct Ho := monoidalStruct d
  exact (((derivedAssociator d).hom.app X).app Y).naturality f

@[reassoc]
theorem μ_natural_left {X X' : C} (f : X ⟶ X') (Y : C)
    [IsCofibrant X] [IsCofibrant X'] [IsCofibrant Y] :
    letI : MonoidalCategoryStruct Ho := monoidalStruct d
    (π).map f ▷ (π).obj Y ≫ (μ d X' Y).hom =
      (μ d X Y).hom ≫ (π).map (f ▷ Y) := by
  let _ : MonoidalCategoryStruct Ho := monoidalStruct d
  exact cofibrantComparison_naturality_left d f Y

@[reassoc]
theorem μ_natural_right (X : C) {Y Y' : C} (f : Y ⟶ Y')
    [IsCofibrant X] [IsCofibrant Y] [IsCofibrant Y'] :
    letI : MonoidalCategoryStruct Ho := monoidalStruct d
    (π).obj X ◁ (π).map f ≫ (μ d X Y').hom =
      (μ d X Y).hom ≫ (π).map (X ◁ f) := by
  let _ : MonoidalCategoryStruct Ho := monoidalStruct d
  exact cofibrantComparison_naturality_right d X f

@[reassoc]
theorem μ_inv_natural_left {X X' : C} (f : X ⟶ X') (Y : C)
    [IsCofibrant X] [IsCofibrant X'] [IsCofibrant Y] :
    letI : MonoidalCategoryStruct Ho := monoidalStruct d
    (π).map (f ▷ Y) ≫ (μ d X' Y).inv =
      (μ d X Y).inv ≫ (π).map f ▷ (π).obj Y := by
  let _ : MonoidalCategoryStruct Ho := monoidalStruct d
  apply (cancel_epi (μ d X Y).hom).mp
  rw [← μ_natural_left_assoc]
  simp only [Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

@[reassoc]
theorem μ_inv_natural_right (X : C) {Y Y' : C} (f : Y ⟶ Y')
    [IsCofibrant X] [IsCofibrant Y] [IsCofibrant Y'] :
    letI : MonoidalCategoryStruct Ho := monoidalStruct d
    (π).map (X ◁ f) ≫ (μ d X Y').inv =
      (μ d X Y).inv ≫ (π).obj X ◁ (π).map f := by
  let _ : MonoidalCategoryStruct Ho := monoidalStruct d
  apply (cancel_epi (μ d X Y).hom).mp
  rw [← μ_natural_right_assoc]
  simp only [Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

/-- The associator source computation is the exact original associator and both Q-counit
calculations. -/
theorem associator_hom_app (X Y Z : C) [IsCofibrant X] [IsCofibrant Y] [IsCofibrant Z] :
    letI : MonoidalCategoryStruct Ho := monoidalStruct d
    letI := TensorCriteria.isCofibrant_tensorObj (inferInstance : TensorCriteria C) X Y
    letI := TensorCriteria.isCofibrant_tensorObj (inferInstance : TensorCriteria C) Y Z
    (α_ ((π).obj X) ((π).obj Y) ((π).obj Z)).hom =
      (μ d X Y).hom ▷ (π).obj Z ≫ (μ d (X ⊗ Y) Z).hom ≫
        (π).map (α_ X Y Z).hom ≫ (μ d X (Y ⊗ Z)).inv ≫
          (π).obj X ◁ (μ d Y Z).inv := by
  let _ : MonoidalCategoryStruct Ho := monoidalStruct d
  let _ : IsCofibrant (X ⊗ Y) :=
    TensorCriteria.isCofibrant_tensorObj (inferInstance : TensorCriteria C) X Y
  let _ : IsCofibrant (Y ⊗ Z) :=
    TensorCriteria.isCofibrant_tensorObj (inferInstance : TensorCriteria C) Y Z
  change (((derivedAssociator d).hom.app ((weakEquivalences C).Q.obj X)).app
      ((weakEquivalences C).Q.obj Y)).app ((weakEquivalences C).Q.obj Z) =
    ((tensor d).map (cofibrantComparison d X Y).hom).app ((weakEquivalences C).Q.obj Z) ≫
      (cofibrantComparison d (X ⊗ Y) Z).hom ≫ (weakEquivalences C).Q.map (α_ X Y Z).hom ≫
        (cofibrantComparison d X (Y ⊗ Z)).inv ≫
          ((tensor d).obj ((weakEquivalences C).Q.obj X)).map (cofibrantComparison d Y Z).inv
  have h := derivedAssociator_cofibrant d X Y Z
  dsimp [leftCofibrantComparison, rightCofibrantComparison] at h
  simpa only [Category.assoc] using h

/-- The two complete derived pentagon paths agree, from the original point-set pentagon
and the exact ordinary computations on all original cofibrant objects. -/
theorem pentagon_natTrans :
    letI : MonoidalCategoryStruct Ho := monoidalStruct d
    ofBifunctor.Pentagon.firstMap (tensor d) (derivedAssociator d) =
      ofBifunctor.Pentagon.secondMap (tensor d) (derivedAssociator d) := by
  let _ : MonoidalCategoryStruct Ho := monoidalStruct d
  apply GeneratedFunctorialReplacements.natTrans₄_ext_cofibrant d
  intro X₁ X₂ X₃ X₄ _ _ _ _
  change MonoidalCategory.Pentagon ((π).obj X₁) ((π).obj X₂)
    ((π).obj X₃) ((π).obj X₄)
  dsimp [MonoidalCategory.Pentagon]
  have h₂ : (((π).obj X₁ ◁ (μ d X₂ X₃).inv) ▷ (π).obj X₄) ≫
      (α_ ((π).obj X₁) ((π).obj X₂ ⊗ (π).obj X₃)
        ((π).obj X₄)).hom ≫
          (π).obj X₁ ◁ ((μ d X₂ X₃).hom ▷ (π).obj X₄) =
      (α_ ((π).obj X₁) ((π).obj (X₂ ⊗ X₃))
        ((π).obj X₄)).hom := by
    simp only [associator_naturality_middle_assoc, ← whiskerLeft_comp, ← comp_whiskerRight,
      Iso.inv_hom_id, id_whiskerRight, whiskerLeft_id, Category.comp_id]
  have h₁ : ((((μ d X₁ X₂).hom ▷ (π).obj X₃) ▷ (π).obj X₄) ≫
      (α_ ((π).obj (X₁ ⊗ X₂)) ((π).obj X₃)
        ((π).obj X₄)).hom ≫
          (μ d X₁ X₂).inv ▷ ((π).obj X₃ ⊗ (π).obj X₄)) =
      (α_ ((π).obj X₁ ⊗ (π).obj X₂) ((π).obj X₃)
        ((π).obj X₄)).hom := by
    simp only [associator_naturality_left_assoc, ← comp_whiskerRight, Iso.hom_inv_id,
      id_whiskerRight, Category.comp_id]
  have h₃ : (((π).obj X₁ ⊗ (π).obj X₂) ◁ (μ d X₃ X₄).hom) ≫
      (α_ ((π).obj X₁) ((π).obj X₂)
        ((π).obj (X₃ ⊗ X₄))).hom ≫
          (π).obj X₁ ◁ ((π).obj X₂ ◁ (μ d X₃ X₄).inv) =
      (α_ ((π).obj X₁) ((π).obj X₂)
        ((π).obj X₃ ⊗ (π).obj X₄)).hom := by
    simp only [associator_naturality_right_assoc, ← whiskerLeft_comp, Iso.hom_inv_id,
      whiskerLeft_id, Category.comp_id]
  rw [associator_hom_app, associator_hom_app,
    whiskerLeft_comp, comp_whiskerRight, comp_whiskerRight, comp_whiskerRight,
    Category.assoc, Category.assoc, Category.assoc, comp_whiskerRight, Category.assoc,
    reassoc_of% h₂, associator_hom_app, ← h₁, ← h₃,
    associator_hom_app, associator_hom_app]
  simp only [Category.assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id, Category.comp_id,
    μ_natural_left_assoc, ← whiskerLeft_comp, Iso.inv_hom_id_assoc]
  rw [← (π).map_comp_assoc, whiskerLeft_comp, ← μ_inv_natural_right_assoc,
    ← (π).map_comp_assoc]
  simp only [Category.assoc, MonoidalCategory.pentagon, CategoryTheory.Functor.map_comp,
    comp_whiskerRight_assoc]
  congr 3
  simp only [← Category.assoc]
  congr
  simp only [← cancel_mono (μ d (X₁ ⊗ X₂) (X₃ ⊗ X₄)).inv, Category.assoc,
    Category.id_comp, whisker_exchange_assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
    id_whiskerRight, ← whiskerLeft_comp, whiskerLeft_id]

/-- The full derived unit triangle holds with the original tensor unit and actual Q-unit map. -/
theorem triangle_natTrans :
    letI : MonoidalCategoryStruct Ho := monoidalStruct d
    ofBifunctor.Triangle.firstMap (tensor d) ((π).obj (𝟙_ C))
      (derivedAssociator d) (derivedLeftUnitor d) =
    ofBifunctor.Triangle.secondMap (tensor d) ((π).obj (𝟙_ C))
      (derivedRightUnitor d) := by
  let _ : MonoidalCategoryStruct Ho := monoidalStruct d
  apply GeneratedFunctorialReplacements.natTrans₂_ext_cofibrant d
  intro X Y _ _
  exact derivedTriangle_cofibrant d X Y

/-- For supplied replacement data and tensor criteria, the Q-derived tensor, projected unitors
and associator satisfy the full pentagon and triangle on `Ho`, giving a monoidal category.
This result supplies neither a symmetric structure nor an internal-Hom closed adjunction. -/
@[instance_reducible]
def monoidalCategory : MonoidalCategory (Ho) := by
  let _ : MonoidalCategoryStruct Ho := monoidalStruct d
  exact MonoidalCategory.ofBifunctor (tensor d) ((π).obj (𝟙_ C)) (derivedAssociator d)
    (derivedLeftUnitor d) (derivedRightUnitor d) (pentagon_natTrans d) (triangle_natTrans d)

end MonoidalHo

end HomotopicalAlgebra.DerivedTensorSource
