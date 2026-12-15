/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionCoefficientNatTrans
public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionFunctorComposition
public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionFunctorIdentity

/-!
# Native coefficient interchange for original mapped resolutions

Horizontal coefficient transport is the actual composite of the native
mapped augmented coefficient maps. Native naturality proves the other
interchange order equal. The native complex-composition comparison
intertwines this map with the original horizontal natural transformation,
and the native identity comparison has the original coefficient square.
No model comparison or interchange equality is supplied.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v u' v' u'' v''

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {E : Type u''} [Category.{v''} E] [Abelian E]
variable (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]
variable [F.PreservesProjectiveObjects] [G.PreservesProjectiveObjects]
variable [F.PreservesHomology] [G.PreservesHomology]
variable {X : C} (P : ProjectiveResolution X)

/-- The actual native coefficient-composition comparison has identity original term maps. -/
@[simp] theorem mapProjectiveResolutionCompIso_hom_f (n : ℕ) :
    (mapProjectiveResolutionCompIso F G P).hom.f n =
      𝟙 (G.obj (F.obj (P.complex.X n))) := rfl

/-- The actual inverse native composition comparison has the same identity term maps. -/
@[simp] theorem mapProjectiveResolutionCompIso_inv_f (n : ℕ) :
    (mapProjectiveResolutionCompIso F G P).inv.f n =
      𝟙 (G.obj (F.obj (P.complex.X n))) := rfl

end CategoryTheory.Functor

namespace CategoryTheory.NatTrans

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {E : Type u''} [Category.{v''} E] [Abelian E]
variable {F F' : C ⥤ D} {G G' : D ⥤ E}
variable [F.Additive] [F'.Additive] [G.Additive] [G'.Additive]
variable [F.PreservesProjectiveObjects] [F'.PreservesProjectiveObjects]
variable [G.PreservesProjectiveObjects] [G'.PreservesProjectiveObjects]
variable [F.PreservesHomology] [F'.PreservesHomology]
variable [G.PreservesHomology] [G'.PreservesHomology]
variable {X : C} (P : ProjectiveResolution X)

/-- The native horizontal coefficient order gives an actual augmented original resolution map. -/
def mapProjectiveResolutionHorizontal (α : F ⟶ F') (β : G ⟶ G') :
    ProjectiveResolution.Hom (G.mapProjectiveResolution (F.mapProjectiveResolution P))
      (G'.mapProjectiveResolution (F'.mapProjectiveResolution P)) ((α ◫ β).app X) :=
  ProjectiveResolution.Hom.cast
    ((mapProjectiveResolution (F.mapProjectiveResolution P) β).comp
      (G'.mapProjectiveResolutionHom (mapProjectiveResolution P α)))
    (hcomp_app α β X).symm

/-- The horizontal map keeps the native outer coefficient before the mapped inner coefficient. -/
theorem mapProjectiveResolutionHorizontal_hom (α : F ⟶ F') (β : G ⟶ G') :
    (mapProjectiveResolutionHorizontal P α β).hom =
      (mapProjectiveResolution (F.mapProjectiveResolution P) β).hom ≫
        (G'.mapProjectiveResolutionHom (mapProjectiveResolution P α)).hom := rfl

/-- Actual augmented coefficient naturality proves interchange with the other composition order. -/
theorem mapProjectiveResolution_interchange (α : F ⟶ F') (β : G ⟶ G') :
    (G.mapProjectiveResolutionHom (mapProjectiveResolution P α)).hom ≫
        (mapProjectiveResolution (F'.mapProjectiveResolution P) β).hom =
      (mapProjectiveResolutionHorizontal P α β).hom :=
  mapProjectiveResolution_hom_naturality (F.mapProjectiveResolution P)
    (F'.mapProjectiveResolution P) β (mapProjectiveResolution P α)

/-- Native complex composition intertwines the original horizontal coefficient transformation. -/
@[reassoc]
theorem mapProjectiveResolutionHorizontal_compIso (α : F ⟶ F') (β : G ⟶ G') :
    (F.mapProjectiveResolutionCompIso G P).hom ≫ (mapProjectiveResolution P (α ◫ β)).hom =
      (mapProjectiveResolutionHorizontal P α β).hom ≫
        (F'.mapProjectiveResolutionCompIso G' P).hom := by
  apply HomologicalComplex.hom_ext
  intro n
  change (𝟙 (G.obj (F.obj (P.complex.X n)))) ≫ (α ◫ β).app (P.complex.X n) =
    (β.app (F.obj (P.complex.X n)) ≫ G'.map (α.app (P.complex.X n))) ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id, hcomp_app]

/-- The inverse native composition comparison retains the same original horizontal map. -/
@[reassoc]
theorem mapProjectiveResolutionHorizontal_compIso_inv (α : F ⟶ F') (β : G ⟶ G') :
    (F.mapProjectiveResolutionCompIso G P).inv ≫
        (mapProjectiveResolutionHorizontal P α β).hom =
      (mapProjectiveResolution P (α ◫ β)).hom ≫
        (F'.mapProjectiveResolutionCompIso G' P).inv := by
  apply (cancel_epi (F.mapProjectiveResolutionCompIso G P).hom).1
  calc
    (F.mapProjectiveResolutionCompIso G P).hom ≫
        ((F.mapProjectiveResolutionCompIso G P).inv ≫
          (mapProjectiveResolutionHorizontal P α β).hom) =
        (mapProjectiveResolutionHorizontal P α β).hom := by
      rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    _ = ((mapProjectiveResolutionHorizontal P α β).hom ≫
          (F'.mapProjectiveResolutionCompIso G' P).hom) ≫
          (F'.mapProjectiveResolutionCompIso G' P).inv := by
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    _ = ((F.mapProjectiveResolutionCompIso G P).hom ≫
          (mapProjectiveResolution P (α ◫ β)).hom) ≫
          (F'.mapProjectiveResolutionCompIso G' P).inv := by
      rw [mapProjectiveResolutionHorizontal_compIso]
    _ = (F.mapProjectiveResolutionCompIso G P).hom ≫
          ((mapProjectiveResolution P (α ◫ β)).hom ≫
            (F'.mapProjectiveResolutionCompIso G' P).inv) := Category.assoc _ _ _

/-- The original native identity comparison has the actual coefficient naturality square. -/
@[reassoc]
theorem mapProjectiveResolution_identityComparison (α : F ⟶ F') :
    (F.mapProjectiveResolutionHom (Functor.mapProjectiveResolutionIdHom P)).hom ≫
        (mapProjectiveResolution P α).hom =
      (mapProjectiveResolution ((𝟭 C).mapProjectiveResolution P) α).hom ≫
        (F'.mapProjectiveResolutionHom (Functor.mapProjectiveResolutionIdHom P)).hom :=
  mapProjectiveResolution_hom_naturality ((𝟭 C).mapProjectiveResolution P) P α
    (Functor.mapProjectiveResolutionIdHom P)

end CategoryTheory.NatTrans
