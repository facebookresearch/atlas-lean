/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.PartialTotalHomologyCoefficientImages

/-!
# Naturality of the original finite homology-image coefficient coordinates

A natural transformation between additive exact coefficient functors commutes with
the finite homology-image and filtration-object comparisons. Its mapped bicomplex
morphism is the native twice-prolonged transformation. The proof retains the
original image inclusions and the actual finite-to-total homology maps.

Native homology-map naturality under a coefficient transformation supplies the
homology coordinates; the finite image and filtration squares follow by cancelling
their monic inclusions. The coefficient transformation may be noninvertible.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v u' v'

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D]
  (F G : C ⥤ D) [F.Additive] [G.Additive] (α : F ⟶ G)
  (K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ))

local notation "β" =>
  ((α.mapHomologicalComplex (ComplexShape.down ℕ)).mapHomologicalComplex
    (ComplexShape.down ℕ)).app K

section Homology

variable [F.PreservesHomology] [G.PreservesHomology]

/-- The original finite partial-total homology coefficient comparison is natural
under the actual mapped bicomplex coefficient morphism. -/
@[reassoc]
theorem mapPartialTotalHomologyIso_hom_coefficient_naturality (n p : ℕ) :
    α.app ((K.partialTotal p).homology n) ≫ (mapPartialTotalHomologyIso G K n p).hom =
      (mapPartialTotalHomologyIso F K n p).hom ≫
        HomologicalComplex.homologyMap ((mapBicomplex F K).partialTotalHom β p) n := by
  have hcmp := congrArg (fun f ↦ HomologicalComplex.homologyMap f n)
    (mapPartialTotalIso_hom_coefficient_naturality F α K p)
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at hcmp
  have hraw := ShortComplex.homologyMap_mapNatTrans ((K.partialTotal p).sc n) α
  change HomologicalComplex.homologyMap
      ((α.mapHomologicalComplex (ComplexShape.down ℕ)).app (K.partialTotal p)) n =
    (((K.partialTotal p).sc n).mapHomologyIso F).hom ≫
      α.app ((K.partialTotal p).homology n) ≫
        (((K.partialTotal p).sc n).mapHomologyIso G).inv at hraw
  rw [hraw] at hcmp
  have h := (((K.partialTotal p).sc n).mapHomologyIso F).inv ≫= hcmp
  simpa only [mapPartialTotalHomologyIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Category.assoc, Iso.inv_hom_id_assoc] using h

/-- The original total-homology coefficient comparison is natural under the same
native mapped bicomplex coefficient morphism. -/
@[reassoc]
theorem mapTotalHomologyIso_hom_coefficient_naturality (n : ℕ) :
    α.app ((K.total (ComplexShape.down ℕ)).homology n) ≫ (mapTotalHomologyIso G K n).hom =
      (mapTotalHomologyIso F K n).hom ≫
        HomologicalComplex.homologyMap (total.map β (ComplexShape.down ℕ)) n := by
  have hcmp := congrArg (fun f ↦ HomologicalComplex.homologyMap f n)
    (mapTotalIsoOfHasTotal_coefficient_naturality F G (ComplexShape.down ℕ) K α)
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at hcmp
  have hraw := ShortComplex.homologyMap_mapNatTrans
    ((K.total (ComplexShape.down ℕ)).sc n) α
  change HomologicalComplex.homologyMap
      ((α.mapHomologicalComplex (ComplexShape.down ℕ)).app
        (K.total (ComplexShape.down ℕ))) n =
    (((K.total (ComplexShape.down ℕ)).sc n).mapHomologyIso F).hom ≫
      α.app ((K.total (ComplexShape.down ℕ)).homology n) ≫
        (((K.total (ComplexShape.down ℕ)).sc n).mapHomologyIso G).inv at hraw
  rw [hraw] at hcmp
  have h := (((K.total (ComplexShape.down ℕ)).sc n).mapHomologyIso F).inv ≫= hcmp
  simpa only [mapTotalHomologyIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Category.assoc, Iso.inv_hom_id_assoc] using h

end Homology

section Images

variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- Finite homology-image coefficient coordinates are natural under an arbitrary
exact coefficient transformation and the original native image map. -/
@[reassoc]
theorem mapPartialTotalFiniteHomologyImageIso_hom_coefficient_naturality (n p : ℕ) :
    α.app (image (HomologicalComplex.homologyMap (K.partialTotalι p) n)) ≫
        (mapPartialTotalFiniteHomologyImageIso G K n p).hom =
      (mapPartialTotalFiniteHomologyImageIso F K n p).hom ≫
        partialTotalFiniteHomologyImageMap β n p := by
  apply (cancel_mono (image.ι (HomologicalComplex.homologyMap
    ((mapBicomplex G K).partialTotalι p) n))).1
  simp only [Category.assoc, mapPartialTotalFiniteHomologyImageIso_hom_ι,
    partialTotalFiniteHomologyImageMap_ι,
    mapPartialTotalFiniteHomologyImageIso_hom_ι_assoc,
    ← mapTotalHomologyIso_hom_coefficient_naturality F G α K]
  simpa only [Category.assoc] using
    (α.naturality (image.ι (HomologicalComplex.homologyMap (K.partialTotalι p) n))).symm
      =≫ (mapTotalHomologyIso G K n).hom

/-- The original finite filtration-object coefficient coordinates commute with
an arbitrary exact coefficient transformation and its actual filtration map. -/
@[reassoc]
theorem mapPartialTotalFiniteHomologyFiltrationObjIso_hom_coefficient_naturality
    (n p : ℕ) :
    α.app ((K.partialTotalHomologyFiltration n).obj ((p : ℤ) : EInt)) ≫
        (mapPartialTotalFiniteHomologyFiltrationObjIso G K n p).hom =
      (mapPartialTotalFiniteHomologyFiltrationObjIso F K n p).hom ≫
        partialTotalHomologyFiltrationMapComponent β n ((p : ℤ) : EInt) := by
  apply (cancel_mono
    (((mapBicomplex G K).partialTotalHomologyFiltration n).ι.app ((p : ℤ) : EInt))).1
  simp only [Category.assoc, mapPartialTotalFiniteHomologyFiltrationObjIso_hom_ι,
    partialTotalHomologyFiltrationMapComponent_ι,
    mapPartialTotalFiniteHomologyFiltrationObjIso_hom_ι_assoc,
    ← mapTotalHomologyIso_hom_coefficient_naturality F G α K]
  simpa only [Category.assoc] using
    (α.naturality ((K.partialTotalHomologyFiltration n).ι.app ((p : ℤ) : EInt))).symm
      =≫ (mapTotalHomologyIso G K n).hom

end Images

end HomologicalComplex₂
