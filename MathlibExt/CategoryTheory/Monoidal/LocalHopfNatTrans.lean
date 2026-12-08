/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.LocalBimonNatTrans
public import MathlibExt.CategoryTheory.Monoidal.LocalHopfFunctor

/-!
# Monoidal natural transformations of native local Hopf images

The native bimonoid component lifts through the actual induced
category of Hopf objects. Naturality at the source antipode proves
commutation with the two constructed antipodes. Jointly supported
objects yield an actual natural transformation of the Hopf image
functors.

Output unit, multiplication, coproduct, counit and antipode laws
are constructed using the actual local comparisons. No output
structure or output preservation law is supplied.
-/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal

universe uC vC uD vD

namespace CategoryTheory.Hopf.LocalImage

variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type uD} [Category.{vD} D] [MonoidalCategory D] [BraidedCategory D]
  (F G : C ⥤ D) [F.LaxMonoidal] [G.LaxMonoidal] [F.LaxBraided] [G.LaxBraided]
  [IsIso (ε F)] [IsIso (ε G)]
  (τ : F ⟶ G) [NatTrans.IsMonoidal τ]
  (A : Hopf C)
  [IsIso (μ F A.X A.X)] [IsIso (μ F A.X (A.X ⊗ A.X))]
  [IsIso (μ G A.X A.X)] [IsIso (μ G A.X (A.X ⊗ A.X))]

/-- The actual native bimonoid component lifts to the constructed native Hopf objects. -/
def component : object F A.X ⟶ object G A.X :=
  InducedCategory.homMk (Bimon.LocalImage.component F G τ A.toBimon)

/-- The actual Hopf component retains the original source-functor natural-transformation component. -/
@[simp] theorem component_base :
    (component F G τ A).hom.hom.hom = τ.app A.X := rfl

/-- Naturality at the actual source antipode proves output antipode commutation. -/
@[reassoc]
theorem component_antipode :
    (component F G τ A).hom.hom.hom ≫ HopfObj.antipode (X := (object G A.X).X) =
      HopfObj.antipode (X := (object F A.X).X) ≫ (component F G τ A).hom.hom.hom :=
  (τ.naturality (HopfObj.antipode (X := A.X))).symm

/-- The actual output component preserves the constructed units. -/
theorem component_one :
    MonObj.one (X := (object F A.X).X) ≫ (component F G τ A).hom.hom.hom =
      MonObj.one (X := (object G A.X).X) :=
  IsMonHom.one_hom _

/-- The actual output component preserves the constructed multiplication. -/
theorem component_mul :
    MonObj.mul (X := (object F A.X).X) ≫ (component F G τ A).hom.hom.hom =
      ((component F G τ A).hom.hom.hom ⊗ₘ (component F G τ A).hom.hom.hom) ≫
        MonObj.mul (X := (object G A.X).X) :=
  IsMonHom.mul_hom _

/-- The actual output component preserves the constructed counits. -/
theorem component_counit :
    (component F G τ A).hom.hom.hom ≫ ComonObj.counit (X := (object G A.X).X) =
      ComonObj.counit (X := (object F A.X).X) :=
  Bimon.LocalImage.component_counit F G τ A.toBimon

/-- The actual output component preserves the constructed coproducts. -/
theorem component_comul :
    (component F G τ A).hom.hom.hom ≫ ComonObj.comul (X := (object G A.X).X) =
      ComonObj.comul (X := (object F A.X).X) ≫
        ((component F G τ A).hom.hom.hom ⊗ₘ (component F G τ A).hom.hom.hom) :=
  Bimon.LocalImage.component_comul F G τ A.toBimon

variable {A}

/-- The actual local comparison property jointly supporting the two functors. -/
def JointSupports (A : Hopf C) : Prop := Supports F A ∧ Supports G A

/-- The native full category of jointly supported original Hopf objects. -/
abbrev JointSupported := (JointSupports F G : ObjectProperty (Hopf C)).FullSubcategory

instance joint_left_square (A : JointSupported F G) : IsIso (μ F A.obj.X A.obj.X) :=
  A.property.1.1
instance joint_left_triple (A : JointSupported F G) :
    IsIso (μ F A.obj.X (A.obj.X ⊗ A.obj.X)) := A.property.1.2
instance joint_right_square (A : JointSupported F G) : IsIso (μ G A.obj.X A.obj.X) :=
  A.property.2.1
instance joint_right_triple (A : JointSupported F G) :
    IsIso (μ G A.obj.X (A.obj.X ⊗ A.obj.X)) := A.property.2.2

/-- Joint support earns membership of the first original supported source category. -/
def intoLeft : JointSupported F G ⥤ Supported F :=
  (Supports F : ObjectProperty (Hopf C)).lift
    (JointSupports F G : ObjectProperty (Hopf C)).ι (fun A => A.property.1)

/-- Joint support earns membership of the second original supported source category. -/
def intoRight : JointSupported F G ⥤ Supported G :=
  (Supports G : ObjectProperty (Hopf C)).lift
    (JointSupports F G : ObjectProperty (Hopf C)).ι (fun A => A.property.2)

/-- The actual monoidal components form a natural transformation of native local Hopf image functors. -/
def componentNatTrans :
    intoLeft F G ⋙ functor F ⟶ intoRight F G ⋙ functor G where
  app A := component F G τ A.obj
  naturality {A B} h := by
    apply InducedCategory.hom_ext
    apply Bimon.ext
    exact τ.naturality h.hom.hom.hom.hom

/-- The actual functor component has the original natural-transformation component as carrier map. -/
@[simp] theorem componentNatTrans_base (A : JointSupported F G) :
    ((componentNatTrans F G τ).app A).hom.hom.hom = τ.app A.obj.X := rfl

end CategoryTheory.Hopf.LocalImage
