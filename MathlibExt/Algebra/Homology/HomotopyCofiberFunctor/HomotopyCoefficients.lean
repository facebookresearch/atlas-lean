/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiberFunctor.Coefficients
public import MathlibExt.Algebra.Homology.HomotopyCofiberFunctor.HomotopySquare

/-!
# Additive change of a homotopy-square cofiber map

An additive functor carries the specified square homotopy to the native
mapped homotopy. The actual cofiber map then commutes with the native
coefficient isomorphisms. Both the diagonal maps and the off-diagonal
homotopy are transported, for every complex shape and independent
category-object, morphism and indexing universes.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v u' v' w

namespace HomologicalComplex.homotopyCofiber

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {D : Type u'} [Category.{v'} D] [Preadditive D]
  {ι : Type w} {c : ComplexShape ι} [DecidableRel c.Rel]
  (J : C ⥤ D) [J.Additive]
  {F G F' G' : HomologicalComplex C c} {φ : F ⟶ G} {ψ : F' ⟶ G'}
  {a : F ⟶ F'} {b : G ⟶ G'}

/-- Transport the actual square homotopy through an additive functor,
using the native mapped homotopy and the functor's composition laws. -/
def mapSquareHomotopy (H : Homotopy (φ ≫ b) (a ≫ ψ)) :
    Homotopy ((J.mapHomologicalComplex c).map φ ≫ (J.mapHomologicalComplex c).map b)
      ((J.mapHomologicalComplex c).map a ≫ (J.mapHomologicalComplex c).map ψ) :=
  (Homotopy.ofEq ((J.mapHomologicalComplex c).map_comp φ b).symm).trans
    ((J.mapHomotopy H).trans
      (Homotopy.ofEq ((J.mapHomologicalComplex c).map_comp a ψ)))

@[simp]
theorem mapSquareHomotopy_hom (H : Homotopy (φ ≫ b) (a ≫ ψ)) (i j : ι) :
    (mapSquareHomotopy J H).hom i j = J.map (H.hom i j) := by
  simp [mapSquareHomotopy, Homotopy.trans, Homotopy.ofEq]

variable [HasHomotopyCofiber φ] [HasHomotopyCofiber ψ]
  [HasHomotopyCofiber ((J.mapHomologicalComplex c).map φ)]
  [HasHomotopyCofiber ((J.mapHomologicalComplex c).map ψ)]

private theorem map_inl_objIso_hom (i j : ι) (hji : c.Rel j i) :
    J.map (inlX ψ i j hji) ≫ (mapHomologicalComplexObjXIso ψ J j).hom =
      inlX ((J.mapHomologicalComplex c).map ψ) i j hji := by
  rw [← inlX_mapHomologicalComplexObjXIso_inv_assoc ψ J i j hji,
    Iso.inv_hom_id, Category.comp_id]

/-- Naturality of the native coefficient isomorphism for the actual
homotopy-square cofiber map, with no exactness or predecessor hypothesis. -/
@[reassoc]
theorem mapOfHomotopyAnyShape_mapHomologicalComplexObjIso_hom
    (H : Homotopy (φ ≫ b) (a ≫ ψ)) :
    (J.mapHomologicalComplex c).map (mapOfHomotopyAnyShape H) ≫
      (mapHomologicalComplexObjIso ψ J).hom =
        (mapHomologicalComplexObjIso φ J).hom ≫
          mapOfHomotopyAnyShape (mapSquareHomotopy J H) := by
  apply (cancel_epi (mapHomologicalComplexObjIso φ J).inv).1
  rw [Iso.inv_hom_id_assoc]
  ext i
  change (mapHomologicalComplexObjXIso φ J i).inv ≫
      J.map ((mapOfHomotopyAnyShape H).f i) ≫
        (mapHomologicalComplexObjXIso ψ J i).hom =
      (mapOfHomotopyAnyShape (mapSquareHomotopy J H)).f i
  have hr : inrX ((J.mapHomologicalComplex c).map φ) i ≫
      (mapHomologicalComplexObjXIso φ J i).inv ≫
        J.map ((mapOfHomotopyAnyShape H).f i) ≫
          (mapHomologicalComplexObjXIso ψ J i).hom =
      inrX ((J.mapHomologicalComplex c).map φ) i ≫
        (mapOfHomotopyAnyShape (mapSquareHomotopy J H)).f i := by
    rw [inrX_mapHomologicalComplexObjXIso_inv_assoc,
      ← Functor.map_comp_assoc, inrX_mapOfHomotopyAnyShape_f,
      Functor.map_comp, Category.assoc, map_inrX_mapHomologicalComplexObjXIso_hom]
    simp only [inrX_mapOfHomotopyAnyShape_f]
    rfl
  by_cases hi : c.Rel i (c.next i)
  · apply ext_from_X ((J.mapHomologicalComplex c).map φ) (c.next i) i hi
    · rw [inlX_mapHomologicalComplexObjXIso_inv_assoc,
        ← Functor.map_comp_assoc, inlX_mapOfHomotopyAnyShape_f]
      simp only [Functor.map_add, Functor.map_comp, Preadditive.add_comp,
        Category.assoc, map_inl_objIso_hom, map_inrX_mapHomologicalComplexObjXIso_hom,
        inlX_mapOfHomotopyAnyShape_f, mapSquareHomotopy_hom]
      rfl
    · exact hr
  · exact ext_from_X' ((J.mapHomologicalComplex c).map φ) i hi hr

end HomologicalComplex.homotopyCofiber
