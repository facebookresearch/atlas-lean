/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.LocalHopfNatIsoSupport

/-!
# Native Hopf image comparison under monoidal natural isomorphisms

Local comparison support is transported from the original functor.
The native Hopf components of the monoidal natural isomorphism and
its inverse form actual inverse morphisms. They give a natural
isomorphism between the two received Hopf image functors, with the
original natural isomorphism components as underlying morphisms.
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
  (e : F ≅ G) [NatTrans.IsMonoidal e.hom]

/-- Actual monoidal source-functor isomorphism components give inverse native Hopf morphisms. -/
def componentIso (A : Supported F) :
    (functor F).obj A ≅ (supportFunctor F G e ⋙ functor G).obj A := by
  have hG : Supports G A.obj := supports_of_monoidalNatIso F G e A.obj A.property
  letI : IsIso (μ G A.obj.X A.obj.X) := hG.1
  letI : IsIso (μ G A.obj.X (A.obj.X ⊗ A.obj.X)) := hG.2
  exact
    { hom := component F G e.hom A.obj
      inv := component G F e.inv A.obj
      hom_inv_id := by
        apply InducedCategory.hom_ext
        apply Bimon.ext
        exact e.hom_inv_id_app A.obj.X
      inv_hom_id := by
        apply InducedCategory.hom_ext
        apply Bimon.ext
        exact e.inv_hom_id_app A.obj.X }

/-- The actual comparison morphism is the original natural isomorphism component. -/
@[simp] theorem componentIso_hom_base (A : Supported F) :
    (componentIso F G e A).hom.hom.hom.hom = e.hom.app A.obj.X := rfl

/-- The actual inverse comparison is the original inverse natural isomorphism component. -/
@[simp] theorem componentIso_inv_base (A : Supported F) :
    (componentIso F G e A).inv.hom.hom.hom = e.inv.app A.obj.X := rfl

/-- The original monoidal natural isomorphism gives the actual native Hopf image natural isomorphism. -/
def imageNatIso :
    functor F ≅ supportFunctor F G e ⋙ functor G :=
  NatIso.ofComponents (componentIso F G e) (fun {A B} h => by
    apply InducedCategory.hom_ext
    apply Bimon.ext
    exact e.hom.naturality h.hom.hom.hom.hom)

/-- Forgetting the actual image natural isomorphism retains the original component. -/
@[simp] theorem imageNatIso_hom_base (A : Supported F) :
    ((imageNatIso F G e).hom.app A).hom.hom.hom = e.hom.app A.obj.X := rfl

/-- Its actual inverse retains the inverse component without another choice of output map. -/
@[simp] theorem imageNatIso_inv_base (A : Supported F) :
    ((imageNatIso F G e).inv.app A).hom.hom.hom = e.inv.app A.obj.X := rfl

/-- Actual antipodes commute with the native image comparison. -/
@[reassoc]
theorem imageNatIso_antipode (A : Supported F) :
    ((imageNatIso F G e).hom.app A).hom.hom.hom ≫
        HopfObj.antipode (X := ((supportFunctor F G e ⋙ functor G).obj A).X) =
      HopfObj.antipode (X := ((functor F).obj A).X) ≫
        ((imageNatIso F G e).hom.app A).hom.hom.hom := by
  exact (e.hom.naturality (HopfObj.antipode (X := A.obj.X))).symm

/-- The actual comparison preserves the native image units. -/
theorem imageNatIso_one (A : Supported F) :
    MonObj.one (X := ((functor F).obj A).X) ≫
        ((imageNatIso F G e).hom.app A).hom.hom.hom =
      MonObj.one (X := ((supportFunctor F G e ⋙ functor G).obj A).X) :=
  IsMonHom.one_hom _

/-- The actual comparison preserves the constructed native image coproduct. -/
theorem imageNatIso_comul (A : Supported F) :
    ((imageNatIso F G e).hom.app A).hom.hom.hom ≫
        ComonObj.comul (X := ((supportFunctor F G e ⋙ functor G).obj A).X) =
      ComonObj.comul (X := ((functor F).obj A).X) ≫
        (((imageNatIso F G e).hom.app A).hom.hom.hom ⊗ₘ
          ((imageNatIso F G e).hom.app A).hom.hom.hom) :=
  IsComonHom.hom_comul _

end CategoryTheory.Hopf.LocalImage
