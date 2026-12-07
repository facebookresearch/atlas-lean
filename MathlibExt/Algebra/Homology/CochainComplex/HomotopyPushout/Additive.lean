/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CochainComplex.HomotopyPushout.Basic
public import MathlibExt.Algebra.Homology.HomotopyCofiberMappingCone

/-!
# Additive change of the coefficient category

An additive functor preserves the signed span and its native cone through
the canonical biproduct comparison. The resulting homotopy-pushout
isomorphism commutes with both target inclusions. This statement concerns
the actual complexes and needs no exactness assumption on the functor.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v u' v'

namespace CochainComplex.HomotopyPushout

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [HasBinaryBiproducts D]
  (H : C ⥤ D) [H.Additive]
variable {X Y Z : CochainComplex C ℤ} (f : X ⟶ Y) (g : X ⟶ Z)

/-- The native biproduct comparison identifies the image of the signed span
with the signed span of the two mapped legs. -/
theorem map_signedSpanMap :
    (H.mapHomologicalComplex (ComplexShape.up ℤ)).map (signedSpanMap f g) ≫
      ((H.mapHomologicalComplex (ComplexShape.up ℤ)).mapBiprod Y Z).hom =
        signedSpanMap
          ((H.mapHomologicalComplex (ComplexShape.up ℤ)).map f)
          ((H.mapHomologicalComplex (ComplexShape.up ℤ)).map g) := by
  simpa only [signedSpanMap, Functor.map_neg] using
    biprod.map_lift_mapBiprod (H.mapHomologicalComplex (ComplexShape.up ℤ)) Y Z f (-g)

/-- The coefficient comparison is a genuine isomorphism of signed-span arrows. -/
def mapSignedSpanArrowIso :
    Arrow.mk ((H.mapHomologicalComplex (ComplexShape.up ℤ)).map (signedSpanMap f g)) ≅
      Arrow.mk (signedSpanMap
        ((H.mapHomologicalComplex (ComplexShape.up ℤ)).map f)
        ((H.mapHomologicalComplex (ComplexShape.up ℤ)).map g)) :=
  Arrow.isoMk (Iso.refl _)
    ((H.mapHomologicalComplex (ComplexShape.up ℤ)).mapBiprod Y Z) (by
      simpa only [Iso.refl_hom, Category.id_comp] using (map_signedSpanMap H f g).symm)

/-- Additive coefficient change preserves the homotopy pushout through the
native cone comparison and the native arrow-isomorphism map. -/
def mapObjIso :
    (H.mapHomologicalComplex (ComplexShape.up ℤ)).obj (obj f g) ≅
      obj ((H.mapHomologicalComplex (ComplexShape.up ℤ)).map f)
        ((H.mapHomologicalComplex (ComplexShape.up ℤ)).map g) :=
  mappingCone.mapHomologicalComplexIso (signedSpanMap f g) H ≪≫
    HomologicalComplex.homotopyCofiber.mapArrowIso _ _
      (fun j : ℤ => ⟨j - 1, by simp⟩) (mapSignedSpanArrowIso H f g)

/-- The complete target inclusion commutes with additive coefficient change. -/
@[reassoc]
theorem map_inr_mapObjIso_hom :
    (H.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (mappingCone.inr (signedSpanMap f g)) ≫ (mapObjIso H f g).hom =
      ((H.mapHomologicalComplex (ComplexShape.up ℤ)).mapBiprod Y Z).hom ≫
        mappingCone.inr (signedSpanMap
          ((H.mapHomologicalComplex (ComplexShape.up ℤ)).map f)
          ((H.mapHomologicalComplex (ComplexShape.up ℤ)).map g)) := by
  dsimp only [mapObjIso, Iso.trans_hom]
  rw [← Category.assoc, mappingCone.map_inr]
  exact HomologicalComplex.homotopyCofiber.inr_mapArrowHom
    (fun j : ℤ => ⟨j - 1, by simp⟩) (mapSignedSpanArrowIso H f g).hom

@[reassoc (attr := simp)]
theorem map_left_mapObjIso_hom :
    (H.mapHomologicalComplex (ComplexShape.up ℤ)).map (left f g) ≫
      (mapObjIso H f g).hom =
        left ((H.mapHomologicalComplex (ComplexShape.up ℤ)).map f)
          ((H.mapHomologicalComplex (ComplexShape.up ℤ)).map g) := by
  have h : (H.mapHomologicalComplex (ComplexShape.up ℤ)).map (biprod.inl : Y ⟶ Y ⊞ Z) ≫
      ((H.mapHomologicalComplex (ComplexShape.up ℤ)).mapBiprod Y Z).hom = biprod.inl := by
    apply biprod.hom_ext <;>
      simp [Functor.mapBiprod_hom, Category.assoc, ← Functor.map_comp]
  rw [left, Functor.map_comp, Category.assoc, map_inr_mapObjIso_hom, ← Category.assoc, h]
  rfl

@[reassoc (attr := simp)]
theorem map_right_mapObjIso_hom :
    (H.mapHomologicalComplex (ComplexShape.up ℤ)).map (right f g) ≫
      (mapObjIso H f g).hom =
        right ((H.mapHomologicalComplex (ComplexShape.up ℤ)).map f)
          ((H.mapHomologicalComplex (ComplexShape.up ℤ)).map g) := by
  have h : (H.mapHomologicalComplex (ComplexShape.up ℤ)).map (biprod.inr : Z ⟶ Y ⊞ Z) ≫
      ((H.mapHomologicalComplex (ComplexShape.up ℤ)).mapBiprod Y Z).hom = biprod.inr := by
    apply biprod.hom_ext <;>
      simp [Functor.mapBiprod_hom, Category.assoc, ← Functor.map_comp]
  rw [right, Functor.map_comp, Category.assoc, map_inr_mapObjIso_hom, ← Category.assoc, h]
  rfl

end CochainComplex.HomotopyPushout
