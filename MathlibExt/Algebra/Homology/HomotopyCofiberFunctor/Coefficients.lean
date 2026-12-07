/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiberFunctor.ZeroNextTerms

/-!
# Naturality of additive coefficient change for cofibers

The native isomorphism between an additive image of a cofiber and the
cofiber of the mapped arrow is natural for all strict arrow squares and
all complex shapes. It therefore gives a natural isomorphism between
the two compositions of coefficient change and the cofiber functor.
No exactness or predecessor assumption is imposed on this comparison
of the actual complexes.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v u' v' w

namespace HomologicalComplex.homotopyCofiber

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {D : Type u'} [Category.{v'} D] [Preadditive D]
  {ι : Type w} {c : ComplexShape ι} [DecidableRel c.Rel]
  (H : C ⥤ D) [H.Additive]
  {F G F' G' : HomologicalComplex C c} {φ : F ⟶ G} {ψ : F' ⟶ G'}
  [HasHomotopyCofiber φ] [HasHomotopyCofiber ψ]
  [HasHomotopyCofiber ((H.mapHomologicalComplex c).map φ)]
  [HasHomotopyCofiber ((H.mapHomologicalComplex c).map ψ)]

private theorem map_inlX_objIso_hom (i j : ι) (hij : c.Rel j i) :
    H.map (inlX φ i j hij) ≫ (mapHomologicalComplexObjXIso φ H j).hom =
      inlX ((H.mapHomologicalComplex c).map φ) i j hij := by
  rw [← inlX_mapHomologicalComplexObjXIso_inv_assoc φ H i j hij,
    Iso.inv_hom_id, Category.comp_id]

/-- The canonical native coefficient isomorphism commutes with every
strict arrow map, including maps at unpaired boundary indices. -/
@[reassoc]
theorem mapArrowHomAnyShape_mapHomologicalComplexObjIso_hom
    (a : Arrow.mk φ ⟶ Arrow.mk ψ) :
    (H.mapHomologicalComplex c).map (mapArrowHomAnyShape a) ≫
      (mapHomologicalComplexObjIso ψ H).hom =
        (mapHomologicalComplexObjIso φ H).hom ≫
          mapArrowHomAnyShape ((H.mapHomologicalComplex c).mapArrow.map a) := by
  apply (cancel_epi (mapHomologicalComplexObjIso φ H).inv).1
  rw [Iso.inv_hom_id_assoc]
  ext i
  change (mapHomologicalComplexObjXIso φ H i).inv ≫
      H.map ((mapArrowHomAnyShape a).f i) ≫
        (mapHomologicalComplexObjXIso ψ H i).hom =
      (mapArrowHomAnyShape ((H.mapHomologicalComplex c).mapArrow.map a)).f i
  have hr : inrX ((H.mapHomologicalComplex c).map φ) i ≫
      (mapHomologicalComplexObjXIso φ H i).inv ≫
        H.map ((mapArrowHomAnyShape a).f i) ≫
          (mapHomologicalComplexObjXIso ψ H i).hom =
      inrX ((H.mapHomologicalComplex c).map φ) i ≫
        (mapArrowHomAnyShape ((H.mapHomologicalComplex c).mapArrow.map a)).f i := by
    rw [inrX_mapHomologicalComplexObjXIso_inv_assoc,
      ← Functor.map_comp_assoc, inrX_mapArrowHomAnyShape, Functor.map_comp,
      Category.assoc, map_inrX_mapHomologicalComplexObjXIso_hom]
    simp only [inrX_mapArrowHomAnyShape]
    rfl
  by_cases hi : c.Rel i (c.next i)
  · apply ext_from_X ((H.mapHomologicalComplex c).map φ) (c.next i) i hi
    · rw [inlX_mapHomologicalComplexObjXIso_inv_assoc,
        ← Functor.map_comp_assoc, inlX_mapArrowHomAnyShape, Functor.map_comp,
        Category.assoc, map_inlX_objIso_hom]
      simp only [inlX_mapArrowHomAnyShape]
      rfl
    · exact hr
  · exact ext_from_X' ((H.mapHomologicalComplex c).map φ) i hi hr

/-- Additive coefficient change preserves the zero represented-source
condition used by the target comparison. -/
theorem sourceNextZero_map (hF : SourceNextZero F) :
    SourceNextZero ((H.mapHomologicalComplex c).obj F) :=
  fun i j hij => Functor.map_isZero H (hF i j hij)

end HomologicalComplex.homotopyCofiber

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [HasBinaryBiproducts D]
  {ι : Type w} {c : ComplexShape ι} [DecidableRel c.Rel]
  (H : C ⥤ D) [H.Additive]

/-- The native additive coefficient comparison as a natural isomorphism
of arbitrary-shape cofiber functors. -/
def homotopyCofiberFunctorAnyShapeMapNatIso :
    homotopyCofiberFunctorAnyShape (C := C) (c := c) ⋙ H.mapHomologicalComplex c ≅
      (H.mapHomologicalComplex c).mapArrow ⋙ homotopyCofiberFunctorAnyShape :=
  NatIso.ofComponents
    (fun φ => homotopyCofiber.mapHomologicalComplexObjIso φ.hom H)
    (fun a => homotopyCofiber.mapArrowHomAnyShape_mapHomologicalComplexObjIso_hom H a)

end HomologicalComplex
