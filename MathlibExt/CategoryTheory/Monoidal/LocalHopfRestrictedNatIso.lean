/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.LocalHopfComponentIso

/-!
# Locally invertible Hopf image natural transformations

A monoidal natural transformation may fail to be invertible on the
whole source category. Its actual carrier-isomorphism locus within
the jointly supported Hopf objects is a native full subcategory.
On that actual locus its image components give a native natural
isomorphism, with inverse Hopf maps constructed by native reflection.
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

/-- The actual source locus where local comparisons and the original carrier component are invertible. -/
def CarrierIsoSupports (A : Hopf C) : Prop :=
  Supports F A ∧ Supports G A ∧ IsIso (τ.app A.X)

/-- The native full subcategory of actual locally invertible original Hopf carriers. -/
abbrev CarrierIsoSupported :=
  (CarrierIsoSupports F G τ : ObjectProperty (Hopf C)).FullSubcategory

instance carrier_left_square (A : CarrierIsoSupported F G τ) :
    IsIso (μ F A.obj.X A.obj.X) := A.property.1.1
instance carrier_left_triple (A : CarrierIsoSupported F G τ) :
    IsIso (μ F A.obj.X (A.obj.X ⊗ A.obj.X)) := A.property.1.2
instance carrier_right_square (A : CarrierIsoSupported F G τ) :
    IsIso (μ G A.obj.X A.obj.X) := A.property.2.1.1
instance carrier_right_triple (A : CarrierIsoSupported F G τ) :
    IsIso (μ G A.obj.X (A.obj.X ⊗ A.obj.X)) := A.property.2.1.2
instance carrier_component_isIso (A : CarrierIsoSupported F G τ) :
    IsIso (τ.app A.obj.X) := A.property.2.2

/-- The actual carrier-isomorphism locus enters the original joint-support category. -/
def carrierIntoJoint : CarrierIsoSupported F G τ ⥤ JointSupported F G :=
  (JointSupports F G : ObjectProperty (Hopf C)).lift
    (CarrierIsoSupports F G τ : ObjectProperty (Hopf C)).ι
    (fun A => ⟨A.property.1, A.property.2.1⟩)

/-- On the actual carrier-isomorphism locus the original component gives a native Hopf isomorphism. -/
def carrierComponentIso (A : CarrierIsoSupported F G τ) :
    object F A.obj.X ≅ object G A.obj.X := by
  letI := component_isIso F G τ A.obj
  exact asIso (component F G τ A.obj)

/-- The restricted forward comparison retains the actual original carrier component. -/
@[simp] theorem carrierComponentIso_hom_base (A : CarrierIsoSupported F G τ) :
    (carrierComponentIso F G τ A).hom.hom.hom.hom = τ.app A.obj.X := rfl

/-- The actual carrier-isomorphism locus receives a native image natural isomorphism. -/
def carrierImageNatIso :
    carrierIntoJoint F G τ ⋙ intoLeft F G ⋙ functor F ≅
      carrierIntoJoint F G τ ⋙ intoRight F G ⋙ functor G :=
  NatIso.ofComponents (carrierComponentIso F G τ) (fun {A B} h => by
    apply InducedCategory.hom_ext
    apply Bimon.ext
    exact τ.naturality h.hom.hom.hom.hom)

/-- The actual restricted image natural isomorphism retains the original component. -/
@[simp] theorem carrierImageNatIso_hom_base (A : CarrierIsoSupported F G τ) :
    ((carrierImageNatIso F G τ).hom.app A).hom.hom.hom = τ.app A.obj.X := rfl

end CategoryTheory.Hopf.LocalImage
