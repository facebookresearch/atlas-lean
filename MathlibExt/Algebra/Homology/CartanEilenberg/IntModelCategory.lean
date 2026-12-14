/-
Copyright (c) Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntModels
public import Mathlib.CategoryTheory.Comma.Basic
public import Mathlib.CategoryTheory.InducedCategory
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# A native category of supplied integer CE models

Objects retain an actual complex and its given CE record. Morphisms are
the native opposite comma-category squares of its augmentation: an actual
complex map and contravariant bicomplex lift, with the original tie.
The induced-category construction supplies identity and composition.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

universe u v

namespace CochainComplex.SpecifiedCE

variable (C : Type u) [Category.{v} C] [Abelian C]

/-- The actual chosen complex and CE resolution, with no expected output model. -/
structure Model where
  /-- The original integer cochain complex. -/
  complex : CochainComplex C ℤ
  /-- Its supplied native integer CE record. -/
  resolution : InjectiveCartanEilenbergResolutionInt complex

/-- The native augmentation comma category reads the resolution-degree-zero row. -/
abbrev Augmentations := Comma
  (HomologicalComplex₂.flipFunctor Cᵒᵖ (.down ℤ) (.down ℤ) ⋙
    HomologicalComplex.eval (ChainComplex Cᵒᵖ ℤ) (.down ℤ) 0)
  (𝟭 (ChainComplex Cᵒᵖ ℤ))

/-- Read the original supplied augmentation as its native comma-category object. -/
def Model.augmentation (X : Model C) : Augmentations C :=
  { left := X.resolution.bicomplex, right := X.complex.op, hom := X.resolution.aug }

/-- The induced category retains all model data and uses actual opposite augmentation squares. -/
abbrev Models := InducedCategory (Augmentations C)ᵒᵖ
  (fun X : Model C => Opposite.op (Model.augmentation C X))

/-- The original complex functor is the native right comma projection and unop functor. -/
def complexFunctor : Models C ⥤ CochainComplex C ℤ :=
  inducedFunctor (fun X : Model C => Opposite.op (Model.augmentation C X)) ⋙
    (Comma.snd _ _).op ⋙ HomologicalComplex.unopFunctor C (.down ℤ)

variable {C}

/-- The supplied lift in a native augmentation square. -/
def lift {X Y : Models C} (f : X ⟶ Y) : Y.resolution.bicomplex ⟶ X.resolution.bicomplex :=
  f.hom.unop.left

/-- The native complex functor retains the actual input complex. -/
@[simp]
theorem complexFunctor_obj (X : Models C) : (complexFunctor C).obj X = X.complex := rfl

/-- Identity squares have the actual identity bicomplex lift. -/
@[simp]
theorem lift_id (X : Models C) : lift (𝟙 X) = 𝟙 X.resolution.bicomplex := rfl

/-- Native opposite comma composition gives the original order of composed lifts. -/
@[reassoc]
theorem lift_comp {X Y Z : Models C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    lift (f ≫ g) = lift g ≫ lift f := rfl

/-- The original augmentation tie is earned from the native comma morphism. -/
theorem lift_augmentation {X Y : Models C} (f : X ⟶ Y) :
    colZeroMap (lift f) ≫ X.resolution.aug = Y.resolution.aug ≫
      (HomologicalComplex.opFunctor C (.up ℤ)).map ((complexFunctor C).map f).op := by
  exact f.hom.unop.w

/-- Package an already-given complex map and genuine CE lift as the native model morphism. -/
def homOfLift {X Y : Models C} (f : X.complex ⟶ Y.complex)
    (w : Y.resolution.bicomplex ⟶ X.resolution.bicomplex)
    (hw : colZeroMap w ≫ X.resolution.aug = Y.resolution.aug ≫
      (HomologicalComplex.opFunctor C (.up ℤ)).map f.op) : X ⟶ Y := by
  let h : Model.augmentation C Y ⟶ Model.augmentation C X :=
    { left := w, right := (HomologicalComplex.opFunctor C (.up ℤ)).map f.op, w := hw }
  exact InducedCategory.homMk h.op

/-- The packaged model morphism retains the original supplied bicomplex lift. -/
@[simp]
theorem lift_homOfLift {X Y : Models C} (f : X.complex ⟶ Y.complex)
    (w : Y.resolution.bicomplex ⟶ X.resolution.bicomplex)
    (hw : colZeroMap w ≫ X.resolution.aug = Y.resolution.aug ≫
      (HomologicalComplex.opFunctor C (.up ℤ)).map f.op) :
    lift (homOfLift f w hw) = w := rfl

/-- Its native complex projection is exactly the original supplied cochain map. -/
@[simp]
theorem complexFunctor_homOfLift {X Y : Models C} (f : X.complex ⟶ Y.complex)
    (w : Y.resolution.bicomplex ⟶ X.resolution.bicomplex)
    (hw : colZeroMap w ≫ X.resolution.aug = Y.resolution.aug ≫
      (HomologicalComplex.opFunctor C (.up ℤ)).map f.op) :
    (complexFunctor C).map (homOfLift f w hw) = f := rfl

end CochainComplex.SpecifiedCE
