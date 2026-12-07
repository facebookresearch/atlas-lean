/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Natural transformations of functors preserving left homology

The canonical homology comparison is natural in the functor as well as
in the short complex. Only preservation of the actual left homology
data is used. In particular, a right exact coefficient functor need
not preserve kernels of unrelated maps or all right homology data.

Every comparison below is the existing native `mapHomologyIso`.
The map data use the actual components of the natural transformation.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD

namespace CategoryTheory.ShortComplex

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  (S : ShortComplex C) [S.HasHomology]
  {F G : C ⥤ D} [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
  [F.PreservesLeftHomologyOf S] [G.PreservesLeftHomologyOf S]
  [(S.map F).HasHomology] [(S.map G).HasHomology]

/-- Actual natural-transformation components form native left homology map data. -/
def leftHomologyMapDataOfNatTrans (τ : F ⟶ G) :
    LeftHomologyMapData (S.mapNatTrans τ)
      (S.homologyData.left.map F) (S.homologyData.left.map G) where
  φK := τ.app S.homologyData.left.K
  φH := τ.app S.homologyData.left.H

/-- The actual induced homology map is obtained through the two canonical comparisons. -/
theorem homologyMap_mapNatTrans_of_preservesLeft (τ : F ⟶ G) :
    homologyMap (S.mapNatTrans τ) =
      (S.mapHomologyIso F).hom ≫ τ.app S.homology ≫ (S.mapHomologyIso G).inv :=
  (leftHomologyMapDataOfNatTrans S τ).homologyMap_eq

/-- Functor components commute with the forward native homology comparisons. -/
@[reassoc]
theorem mapHomologyIso_hom_mapNatTrans (τ : F ⟶ G) :
    homologyMap (S.mapNatTrans τ) ≫ (S.mapHomologyIso G).hom =
      (S.mapHomologyIso F).hom ≫ τ.app S.homology := by
  rw [homologyMap_mapNatTrans_of_preservesLeft S τ]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Functor components commute with the inverse native homology comparisons. -/
@[reassoc]
theorem mapHomologyIso_inv_mapNatTrans (τ : F ⟶ G) :
    τ.app S.homology ≫ (S.mapHomologyIso G).inv =
      (S.mapHomologyIso F).inv ≫ homologyMap (S.mapNatTrans τ) := by
  rw [homologyMap_mapNatTrans_of_preservesLeft S τ]
  simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- The canonical cycles comparison also uses the actual functor component. -/
theorem cyclesMap_mapNatTrans_of_preservesLeft (τ : F ⟶ G) :
    cyclesMap (S.mapNatTrans τ) =
      (S.mapCyclesIso F).hom ≫ τ.app S.cycles ≫ (S.mapCyclesIso G).inv :=
  (leftHomologyMapDataOfNatTrans S τ).cyclesMap_eq

/-- Functor components commute with the forward native cycles comparisons. -/
@[reassoc]
theorem mapCyclesIso_hom_mapNatTrans (τ : F ⟶ G) :
    cyclesMap (S.mapNatTrans τ) ≫ (S.mapCyclesIso G).hom =
      (S.mapCyclesIso F).hom ≫ τ.app S.cycles := by
  rw [cyclesMap_mapNatTrans_of_preservesLeft S τ]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Functor components commute with the inverse native cycles comparisons. -/
@[reassoc]
theorem mapCyclesIso_inv_mapNatTrans (τ : F ⟶ G) :
    τ.app S.cycles ≫ (S.mapCyclesIso G).inv =
      (S.mapCyclesIso F).inv ≫ cyclesMap (S.mapNatTrans τ) := by
  rw [cyclesMap_mapNatTrans_of_preservesLeft S τ]
  simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]

end CategoryTheory.ShortComplex
