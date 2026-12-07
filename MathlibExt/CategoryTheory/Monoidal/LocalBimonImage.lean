/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Bimon_
public import MathlibExt.CategoryTheory.Monoidal.ComonObjKunnethFunctor

/-!
# Bimonoid images under local tensor comparisons

A braided lax monoidal functor lifts natively to monoid objects. Local
invertibility of its square and triple tensor comparisons then constructs
the image comonoid in that monoid category. Thus the native bimonoid
compatibility laws are constructed along with the multiplication, unit,
coproduct and counit. No image bimonoid structure is supplied.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal

universe uC vC uD vD

namespace CategoryTheory.Bimon.LocalImage

variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type uD} [Category.{vD} D] [MonoidalCategory D] [BraidedCategory D]
  (F : C ⥤ D) [F.LaxMonoidal] [F.LaxBraided] [IsIso (ε F)]

local instance mapMonUnit_isIso : IsIso (ε F.mapMon) := by
  letI : IsIso ((Mon.forget D).map (ε F.mapMon)) := by
    change IsIso (ε F)
    infer_instance
  exact isIso_of_reflects_iso (ε F.mapMon) (Mon.forget D)

local instance mapMonTensor_isIso (X Y : Mon C) [IsIso (μ F X.X Y.X)] :
    IsIso (μ F.mapMon X Y) := by
  letI : IsIso ((Mon.forget D).map (μ F.mapMon X Y)) := by
    change IsIso (μ F X.X Y.X)
    infer_instance
  exact isIso_of_reflects_iso (μ F.mapMon X Y) (Mon.forget D)

/-- The actual square and triple comparison hypotheses for a native source bimonoid. -/
def Supports (A : Bimon C) : Prop :=
  IsIso (μ F A.X.X A.X.X) ∧ IsIso (μ F A.X.X (A.X.X ⊗ A.X.X))

/-- The native full subcategory of bimonoids admitting these local comparisons. -/
abbrev Supported := ObjectProperty.FullSubcategory (Supports F)

instance square_isIso (A : Supported F) : IsIso (μ F A.obj.X.X A.obj.X.X) := A.property.1
instance triple_isIso (A : Supported F) :
    IsIso (μ F A.obj.X.X (A.obj.X.X ⊗ A.obj.X.X)) := A.property.2

variable (A : Bimon C) [IsIso (μ F A.X.X A.X.X)]
  [IsIso (μ F A.X.X (A.X.X ⊗ A.X.X))]

/-- The image is the native comonoid constructed in the category of native monoid images. -/
def object : Bimon D := ComonObj.LaxImage.coalgebra F.mapMon A.X

/-- The native image bimonoid has the original functor image as its actual carrier. -/
@[simp] theorem object_carrier : (object F A).X.X = F.obj A.X.X := rfl

/-- Its actual multiplication is the native lax-monoidal image multiplication. -/
theorem object_mul :
    MonObj.mul (X := (object F A).X.X) = μ F A.X.X A.X.X ≫ F.map (MonObj.mul (X := A.X.X)) :=
  rfl

/-- Its actual unit is the native lax-monoidal image of the source unit. -/
theorem object_one :
    MonObj.one (X := (object F A).X.X) = ε F ≫ F.map (MonObj.one (X := A.X.X)) := rfl

/-- The constructed coproduct recovers the source coproduct under the actual tensor comparison. -/
@[reassoc]
theorem object_comul_tensorator :
    ComonObj.comul (X := (object F A).X.X) ≫ μ F A.X.X A.X.X =
      F.map (ComonObj.comul (X := A.X.X)) := by
  have h := ComonObj.LaxImage.comul_tensorator F.mapMon A.X
  have h' := (Mon.forget D).congr_map h
  change ComonObj.comul (X := (object F A).X.X) ≫ μ F A.X.X A.X.X =
    F.map (ComonObj.comul (X := A.X.X)) at h'
  exact h'

/-- The constructed counit recovers the source counit under the actual unit comparison. -/
@[reassoc]
theorem object_counit_unitMap :
    ComonObj.counit (X := (object F A).X.X) ≫ ε F =
      F.map (ComonObj.counit (X := A.X.X)) := by
  have h := ComonObj.LaxImage.counit_unitMap F.mapMon A.X
  have h' := (Mon.forget D).congr_map h
  change ComonObj.counit (X := (object F A).X.X) ≫ ε F =
    F.map (ComonObj.counit (X := A.X.X)) at h'
  exact h'

/-- The source bimonoid map has an actual native bimonoid image. -/
def map {A B : Supported F} (f : A ⟶ B) : object F A.obj ⟶ object F B.obj :=
  Comon.Hom.mk' (F.mapMon.map f.hom.hom)
    (ComonObj.LaxImage.map_counit F.mapMon f.hom.hom)
    (ComonObj.LaxImage.map_comul F.mapMon f.hom.hom)

/-- The image map retains the actual functor image of the source underlying morphism. -/
@[simp] theorem map_base {A B : Supported F} (f : A ⟶ B) :
    (map F f).hom.hom = F.map f.hom.hom.hom := rfl

/-- Local comparison invertibility defines a functor of native bimonoid objects. -/
def functor : Supported F ⥤ Bimon D where
  obj A := object F A.obj
  map f := map F f
  map_id A := by
    apply Bimon.ext
    exact F.map_id A.obj.X.X
  map_comp f g := by
    apply Bimon.ext
    exact F.map_comp f.hom.hom.hom g.hom.hom.hom

/-- The native image map preserves the actual units. -/
theorem map_one {A B : Supported F} (f : A ⟶ B) :
    MonObj.one (X := (object F A.obj).X.X) ≫ (map F f).hom.hom =
      MonObj.one (X := (object F B.obj).X.X) := IsMonHom.one_hom _

/-- The native image map preserves the actual multiplication. -/
theorem map_mul {A B : Supported F} (f : A ⟶ B) :
    MonObj.mul (X := (object F A.obj).X.X) ≫ (map F f).hom.hom =
      ((map F f).hom.hom ⊗ₘ (map F f).hom.hom) ≫
        MonObj.mul (X := (object F B.obj).X.X) := IsMonHom.mul_hom _

/-- The native image map preserves the constructed counits. -/
theorem map_counit {A B : Supported F} (f : A ⟶ B) :
    (map F f).hom.hom ≫ ComonObj.counit (X := (object F B.obj).X.X) =
      ComonObj.counit (X := (object F A.obj).X.X) := by
  have h := ComonObj.LaxImage.map_counit F.mapMon f.hom.hom
  have h' := (Mon.forget D).congr_map h
  exact h'

/-- The native image map preserves the constructed coproducts. -/
theorem map_comul {A B : Supported F} (f : A ⟶ B) :
    (map F f).hom.hom ≫ ComonObj.comul (X := (object F B.obj).X.X) =
      ComonObj.comul (X := (object F A.obj).X.X) ≫
        ((map F f).hom.hom ⊗ₘ (map F f).hom.hom) := by
  have h := ComonObj.LaxImage.map_comul F.mapMon f.hom.hom
  have h' := (Mon.forget D).congr_map h
  exact h'

end CategoryTheory.Bimon.LocalImage
