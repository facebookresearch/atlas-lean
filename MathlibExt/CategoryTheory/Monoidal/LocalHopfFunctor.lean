/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.LocalHopfImage

/-!
# The locally supported Hopf image functor

Hopf objects with the actual square and triple comparisons form a native
full subcategory. The native bimonoid image maps lift through the induced
category of Hopf objects. Their underlying morphisms are the original
functor maps, so identity, composition and antipode naturality hold for
the constructed images.
-/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal

universe uC vC uD vD

namespace CategoryTheory.Hopf.LocalImage

variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type uD} [Category.{vD} D] [MonoidalCategory D] [BraidedCategory D]
  (F : C ⥤ D) [F.LaxMonoidal] [F.LaxBraided] [IsIso (ε F)]

/-- The actual local comparison property for a native source Hopf object. -/
def Supports (A : Hopf C) : Prop := Bimon.LocalImage.Supports F A.toBimon

/-- The native full subcategory of Hopf objects supporting these comparisons. -/
abbrev Supported := ObjectProperty.FullSubcategory (Supports F)

instance square_isIso (A : Supported F) : IsIso (μ F A.obj.X A.obj.X) := A.property.1
instance triple_isIso (A : Supported F) :
    IsIso (μ F A.obj.X (A.obj.X ⊗ A.obj.X)) := A.property.2

/-- Forgetting the antipode retains the exact native bimonoid comparison property. -/
def intoBimon : Supported F ⥤ Bimon.LocalImage.Supported F :=
  (Bimon.LocalImage.Supports F : ObjectProperty (Bimon C)).lift
    ((Supports F : ObjectProperty (Hopf C)).ι ⋙ inducedFunctor Hopf.toBimon)
    (fun A => A.property)

/-- The actual image map in the native induced category of Hopf objects. -/
def map {A B : Supported F} (f : A ⟶ B) : object F A.obj.X ⟶ object F B.obj.X :=
  InducedCategory.homMk ((Bimon.LocalImage.functor F).map ((intoBimon F).map f))

/-- The native Hopf image map has the original mapped underlying morphism. -/
@[simp] theorem map_base {A B : Supported F} (f : A ⟶ B) :
    (map F f).hom.hom.hom = F.map f.hom.hom.hom.hom := rfl

/-- The constructed Hopf image functor on locally supported source objects. -/
def functor : Supported F ⥤ Hopf D where
  obj A := object F A.obj.X
  map f := map F f
  map_id A := by
    apply InducedCategory.hom_ext
    apply Bimon.ext
    exact F.map_id A.obj.X
  map_comp f g := by
    apply InducedCategory.hom_ext
    apply Bimon.ext
    exact F.map_comp f.hom.hom.hom.hom g.hom.hom.hom.hom

/-- Forgetting the received Hopf object retains the original functor carrier. -/
@[simp] theorem functor_obj_X (A : Supported F) : ((functor F).obj A).X = F.obj A.obj.X := rfl

/-- The antipode of the actual received object is the original mapped antipode. -/
@[simp] theorem functor_obj_antipode (A : Supported F) :
    HopfObj.antipode (X := ((functor F).obj A).X) =
      F.map (HopfObj.antipode (X := A.obj.X)) := rfl

/-- The image maps commute with the antipodes of the constructed Hopf objects. -/
@[reassoc]
theorem map_antipode {A B : Supported F} (f : A ⟶ B) :
    (map F f).hom.hom.hom ≫ HopfObj.antipode (X := ((functor F).obj B).X) =
      HopfObj.antipode (X := ((functor F).obj A).X) ≫ (map F f).hom.hom.hom :=
  antipode_naturality F f.hom.hom.hom.hom

/-- The underlying native bimonoid image retains the constructed multiplication. -/
theorem functor_obj_mul (A : Supported F) :
    MonObj.mul (X := ((functor F).obj A).X) =
      μ F A.obj.X A.obj.X ≫ F.map (MonObj.mul (X := A.obj.X)) := rfl

/-- The underlying native bimonoid image retains the constructed unit. -/
theorem functor_obj_one (A : Supported F) :
    MonObj.one (X := ((functor F).obj A).X) =
      ε F ≫ F.map (MonObj.one (X := A.obj.X)) := rfl

/-- The Hopf coproduct is characterized by the original mapped coproduct. -/
@[reassoc] theorem functor_obj_comul_tensorator (A : Supported F) :
    ComonObj.comul (X := ((functor F).obj A).X) ≫ μ F A.obj.X A.obj.X =
      F.map (ComonObj.comul (X := A.obj.X)) :=
  Bimon.LocalImage.object_comul_tensorator F A.obj.toBimon

/-- The Hopf counit is characterized by the original mapped counit. -/
@[reassoc] theorem functor_obj_counit_unitMap (A : Supported F) :
    ComonObj.counit (X := ((functor F).obj A).X) ≫ ε F =
      F.map (ComonObj.counit (X := A.obj.X)) :=
  Bimon.LocalImage.object_counit_unitMap F A.obj.toBimon

end CategoryTheory.Hopf.LocalImage
