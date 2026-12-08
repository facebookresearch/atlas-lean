/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiberFunctor.Restriction
public import MathlibExt.Algebra.Homology.Embedding.RestrictionHomotopyClosed
public import MathlibExt.Algebra.Homology.HomotopyCofiberFunctor.HomotopySquare

/-!
# Closed-image restriction of homotopy-square cofiber maps

The same canonical cofiber restriction comparison transports specified
homotopy squares when the image is closed under both incoming and outgoing
edges. Outgoing closure gives the object comparison; incoming closure
allows the actual square homotopy to restrict. Neither shape is required
to have a predecessor at every index.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w w'

namespace HomologicalComplex.homotopyCofiber

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasBinaryBiproducts C]
  {ι : Type w} {ι' : Type w'} {c : ComplexShape ι} {c' : ComplexShape ι'}
  [DecidableRel c.Rel] [DecidableRel c'.Rel]
  (e : c.Embedding c') [e.IsTruncGE] [e.IsTruncLE]
  {F G F' G' : HomologicalComplex C c'} {φ : F ⟶ G} {ψ : F' ⟶ G'}
  {a : F ⟶ F'} {b : G ⟶ G'} (H : Homotopy (φ ≫ b) (a ≫ ψ))

/-- Restrict the given square homotopy with its native image components. -/
def restrictionSquareHomotopyClosed :
    Homotopy (HomologicalComplex.restrictionMap φ e ≫ HomologicalComplex.restrictionMap b e)
      (HomologicalComplex.restrictionMap a e ≫ HomologicalComplex.restrictionMap ψ e) :=
  (Homotopy.ofEq (HomologicalComplex.restrictionMap_comp φ b e).symm).trans
    ((Homotopy.restrictClosed e H).trans
      (Homotopy.ofEq (HomologicalComplex.restrictionMap_comp a ψ e)))

@[simp]
theorem restrictionSquareHomotopyClosed_hom (i j : ι) :
    (restrictionSquareHomotopyClosed e H).hom i j = H.hom (e.f i) (e.f j) := by
  simp [restrictionSquareHomotopyClosed, Homotopy.trans, Homotopy.ofEq]

/-- The original object comparison is natural for specified homotopy
squares on an image closed under both kinds of edge. -/
@[reassoc]
theorem restrictionIso_homotopySquare_naturality_anyShape :
    HomologicalComplex.restrictionMap (mapOfHomotopyAnyShape H) e ≫ (restrictionIso ψ e).hom =
      (restrictionIso φ e).hom ≫ mapOfHomotopyAnyShape (restrictionSquareHomotopyClosed e H) := by
  ext i
  apply (cancel_epi ((homotopyCofiber φ).restrictionXIso e rfl).inv).1
  by_cases hi : c.Rel i (c.next i)
  · apply ext_from_X φ (e.f (c.next i)) (e.f i) (e.rel hi)
    · rw [HomologicalComplex.restrictionMap_f' (mapOfHomotopyAnyShape H) e rfl]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [inlX_mapOfHomotopyAnyShape_f_assoc]
      simp only [Preadditive.add_comp, Category.assoc]
      rw [inlX_restrictionIso_hom_f_assoc ψ e (c.next i) i hi,
        inrX_restrictionIso_hom_f_assoc ψ e i,
        inlX_restrictionIso_hom_f_assoc φ e (c.next i) i hi,
        inlX_mapOfHomotopyAnyShape_f]
      simp [restrictionSquareHomotopyClosed_hom, HomologicalComplex.restrictionMap,
        Category.assoc, Preadditive.comp_add, Preadditive.add_comp]
    · rw [HomologicalComplex.restrictionMap_f' (mapOfHomotopyAnyShape H) e rfl]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [inrX_mapOfHomotopyAnyShape_f_assoc, inrX_restrictionIso_hom_f ψ e i,
        inrX_restrictionIso_hom_f_assoc φ e i,
        inrX_mapOfHomotopyAnyShape_f]
      simp [HomologicalComplex.restrictionMap, Category.assoc]
  · apply ext_from_X' φ (e.f i) (not_rel_next_of_not_rel_next e i hi)
    rw [HomologicalComplex.restrictionMap_f' (mapOfHomotopyAnyShape H) e rfl]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [inrX_mapOfHomotopyAnyShape_f_assoc, inrX_restrictionIso_hom_f ψ e i,
      inrX_restrictionIso_hom_f_assoc φ e i,
      inrX_mapOfHomotopyAnyShape_f]
    simp [HomologicalComplex.restrictionMap, Category.assoc]

end HomologicalComplex.homotopyCofiber
