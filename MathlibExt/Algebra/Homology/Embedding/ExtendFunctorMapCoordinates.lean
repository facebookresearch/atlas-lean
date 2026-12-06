/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.Embedding.MapExtend

/-!
# Inverse retained coordinates of coefficient extension

The inverse canonical coefficient/extension comparison commutes with
native retained-coordinate identifications. These formulas follow from
the existing public forward coordinate law and the actual comparison
isomorphism. The chosen equality of image degrees is retained.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe w w' uC vC uD vD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C] [HasZeroObject C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D] [HasZeroObject D]
  {ι : Type w} {ι' : Type w'} {c : ComplexShape ι} {c' : ComplexShape ι'}
  (F : C ⥤ D) [F.PreservesZeroMorphisms] (e : c.Embedding c')
  (K : HomologicalComplex C c)

/-- The inverse canonical comparison followed by a retained coordinate
is the coefficient image of the original coordinate. -/
@[reassoc]
theorem mapHomologicalComplexExtendIso_inv_app_f
    {i : ι} {i' : ι'} (h : e.f i = i') :
    ((F.mapHomologicalComplexExtendIso e).inv.app K).f i' ≫
        (((F.mapHomologicalComplex c).obj K).extendXIso e h).hom =
      F.map ((K.extendXIso e h).hom) := by
  let θ := (F.mapHomologicalComplexExtendIso e).app K
  have hθ : θ.inv.f i' ≫ θ.hom.f i' = 𝟙 _ := by
    simpa only [comp_f, id_f] using congrArg (fun f => f.f i') θ.inv_hom_id
  have hF : θ.hom.f i' ≫ F.map ((K.extendXIso e h).hom) =
      (((F.mapHomologicalComplex c).obj K).extendXIso e h).hom :=
    F.mapHomologicalComplexExtendIso_hom_app_f e K i i' h
  change θ.inv.f i' ≫ (((F.mapHomologicalComplex c).obj K).extendXIso e h).hom = _
  calc
    _ = θ.inv.f i' ≫ (θ.hom.f i' ≫ F.map ((K.extendXIso e h).hom)) :=
      congrArg (fun f => θ.inv.f i' ≫ f) hF.symm
    _ = _ :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (fun f => f ≫ F.map ((K.extendXIso e h).hom)) hθ).trans
          (Category.id_comp _))

/-- A coefficient-mapped inverse retained coordinate commutes with the
inverse canonical comparison. -/
@[reassoc]
theorem map_extendXIso_inv_mapHomologicalComplexExtendIso_inv_app_f
    {i : ι} {i' : ι'} (h : e.f i = i') :
    F.map ((K.extendXIso e h).inv) ≫
        ((F.mapHomologicalComplexExtendIso e).inv.app K).f i' =
      (((F.mapHomologicalComplex c).obj K).extendXIso e h).inv := by
  apply (cancel_mono (((F.mapHomologicalComplex c).obj K).extendXIso e h).hom).1
  calc
    _ = F.map ((K.extendXIso e h).inv) ≫ F.map ((K.extendXIso e h).hom) := by
      exact (Category.assoc _ _ _).trans
        (congrArg (fun f => F.map ((K.extendXIso e h).inv) ≫ f)
          (mapHomologicalComplexExtendIso_inv_app_f F e K h))
    _ = 𝟙 _ := by rw [← F.map_comp, (K.extendXIso e h).inv_hom_id, F.map_id]
    _ = _ := (((F.mapHomologicalComplex c).obj K).extendXIso e h).inv_hom_id.symm

end CategoryTheory.Functor
