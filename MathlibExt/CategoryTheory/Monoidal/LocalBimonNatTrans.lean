/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.LocalBimonImage
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Monoidal natural transformations of locally supported bimonoid images

An actual monoidal natural transformation has native monoid image
components. Cancelling the actual local tensor and unit comparisons
proves preservation of the constructed coproduct and counit. The
result is a native bimonoid morphism, with the original natural
transformation component as its underlying morphism.

Jointly supported objects form a native full subcategory, and these
components form a natural transformation of the received image
functors. No output bimonoid structure or preservation law is supplied.
-/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal

universe uC vC uD vD

namespace CategoryTheory.Bimon.LocalImage

variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type uD} [Category.{vD} D] [MonoidalCategory D] [BraidedCategory D]
  (F G : C ⥤ D) [F.LaxMonoidal] [G.LaxMonoidal] [F.LaxBraided] [G.LaxBraided]
  [IsIso (ε F)] [IsIso (ε G)]
  (τ : F ⟶ G) [NatTrans.IsMonoidal τ]
  (A : Bimon C)
  [IsIso (μ F A.X.X A.X.X)] [IsIso (μ F A.X.X (A.X.X ⊗ A.X.X))]
  [IsIso (μ G A.X.X A.X.X)] [IsIso (μ G A.X.X (A.X.X ⊗ A.X.X))]

/-- The actual component preserves the constructed image counits by native unit cancellation. -/
@[reassoc]
theorem component_counit :
    τ.app A.X.X ≫ ComonObj.counit (X := (object G A).X.X) =
      ComonObj.counit (X := (object F A).X.X) := by
  apply (cancel_mono (ε G)).mp
  rw [Category.assoc, object_counit_unitMap G A, ← NatTrans.IsMonoidal.unit,
    ← Category.assoc, object_counit_unitMap F A]
  exact (τ.naturality (ComonObj.counit (X := A.X.X))).symm

/-- The actual component preserves constructed coproducts by cancelling the local tensor comparison. -/
@[reassoc]
theorem component_comul :
    τ.app A.X.X ≫ ComonObj.comul (X := (object G A).X.X) =
      ComonObj.comul (X := (object F A).X.X) ≫ (τ.app A.X.X ⊗ₘ τ.app A.X.X) := by
  apply (cancel_mono (μ G A.X.X A.X.X)).mp
  rw [Category.assoc, object_comul_tensorator G A, Category.assoc,
    ← NatTrans.IsMonoidal.tensor, ← Category.assoc, object_comul_tensorator F A]
  exact (τ.naturality (ComonObj.comul (X := A.X.X))).symm

/-- The native monoid natural-transformation component lifts to the actual constructed bimonoid. -/
def component : object F A ⟶ object G A :=
  Comon.Hom.mk' ((Functor.mapMonNatTrans τ).app A.X)
    (by
      apply (Mon.forget D).map_injective
      exact component_counit F G τ A)
    (by
      apply (Mon.forget D).map_injective
      exact component_comul F G τ A)

/-- The actual image component retains the original natural-transformation morphism. -/
@[simp] theorem component_base : (component F G τ A).hom.hom = τ.app A.X.X := rfl

/-- Native monoid naturality proves actual image-unit preservation. -/
theorem component_one :
    MonObj.one (X := (object F A).X.X) ≫ (component F G τ A).hom.hom =
      MonObj.one (X := (object G A).X.X) :=
  IsMonHom.one_hom _

/-- Native monoid naturality proves actual multiplication preservation. -/
theorem component_mul :
    MonObj.mul (X := (object F A).X.X) ≫ (component F G τ A).hom.hom =
      ((component F G τ A).hom.hom ⊗ₘ (component F G τ A).hom.hom) ≫
        MonObj.mul (X := (object G A).X.X) :=
  IsMonHom.mul_hom _

variable {A}

/-- The actual object property requires the source comparisons for both functors. -/
def JointSupports (A : Bimon C) : Prop := Supports F A ∧ Supports G A

/-- The native full category jointly supported by the two original functors. -/
abbrev JointSupported := (JointSupports F G : ObjectProperty (Bimon C)).FullSubcategory

instance joint_left_square (A : JointSupported F G) : IsIso (μ F A.obj.X.X A.obj.X.X) :=
  A.property.1.1
instance joint_left_triple (A : JointSupported F G) :
    IsIso (μ F A.obj.X.X (A.obj.X.X ⊗ A.obj.X.X)) := A.property.1.2
instance joint_right_square (A : JointSupported F G) : IsIso (μ G A.obj.X.X A.obj.X.X) :=
  A.property.2.1
instance joint_right_triple (A : JointSupported F G) :
    IsIso (μ G A.obj.X.X (A.obj.X.X ⊗ A.obj.X.X)) := A.property.2.2

/-- The original joint property earns entry into the first supported category. -/
def intoLeft : JointSupported F G ⥤ Supported F :=
  (Supports F : ObjectProperty (Bimon C)).lift
    (JointSupports F G : ObjectProperty (Bimon C)).ι (fun A => A.property.1)

/-- The same original joint property earns entry into the second supported category. -/
def intoRight : JointSupported F G ⥤ Supported G :=
  (Supports G : ObjectProperty (Bimon C)).lift
    (JointSupports F G : ObjectProperty (Bimon C)).ι (fun A => A.property.2)

/-- The actual monoidal components form a natural transformation of the native image functors. -/
def componentNatTrans :
    intoLeft F G ⋙ functor F ⟶ intoRight F G ⋙ functor G where
  app A := component F G τ A.obj
  naturality {A B} h := by
    apply Bimon.ext
    exact τ.naturality h.hom.hom.hom

/-- The actual functor component is the original component at the source carrier. -/
@[simp] theorem componentNatTrans_base (A : JointSupported F G) :
    ((componentNatTrans F G τ).app A).hom.hom = τ.app A.obj.X.X := rfl

end CategoryTheory.Bimon.LocalImage
