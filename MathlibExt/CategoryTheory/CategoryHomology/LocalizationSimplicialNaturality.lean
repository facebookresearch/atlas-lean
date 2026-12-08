/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

public import
  MathlibExt.CategoryTheory.CategoryHomology.LocalizationObjectNaturality

/-!
# Naturality of localized coefficient-bar data and simplicial objects

The degreewise localization comparison is natural in the coefficient
system.  Extensionality promotes that square to simplicial data, and the
canonical comparison between postcomposition and data mapping transports it
to genuine simplicial coefficient bars.

This file does not pass to alternating or normalized complexes, homology, or
forgetful comparisons.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Limits
open scoped Simplicial

universe u

namespace CategoryTheory.CategoryHomology

variable {C : Type u} [Category.{u} C]
  {R : Type u} [CommRing R]
  (S : Submonoid R)
  {M N : C ⥤ ModuleCat.{u} R}

local notation "L" => ModuleCat.localizedModuleFunctor S

/-- The coefficient-bar data localization comparison is natural in the
coefficient system. -/
theorem coefficientBarLocalizationDataIso_hom_naturality
    (α : M ⟶ N) :
    (SimplicialObject.Data.mapFunctor L).map
          (coefficientBarDataMap α) ≫
        (coefficientBarLocalizationDataIso S N).hom =
      (coefficientBarLocalizationDataIso S M).hom ≫
        coefficientBarDataMap (Functor.whiskerRight α L) := by
  apply SimplicialObject.Data.Hom.ext
  intro k
  change
    (L).map (coefficientBarMap α k) ≫
        (coefficientBarLocalizationObjIso S N k).hom =
      (coefficientBarLocalizationObjIso S M k).hom ≫
        coefficientBarMap (Functor.whiskerRight α L) k
  exact coefficientBarLocalizationObjIso_hom_naturality S α k

/-- The genuine simplicial coefficient-bar localization comparison is
natural in the coefficient system. -/
theorem coefficientBarLocalizationSimplicialIso_hom_naturality
    (α : M ⟶ N) :
    Functor.whiskerRight (coefficientBarSimplicialMap α) L ≫
        (coefficientBarLocalizationSimplicialIso S N).hom =
      (coefficientBarLocalizationSimplicialIso S M).hom ≫
        coefficientBarSimplicialMap
          (Functor.whiskerRight α L) := by
  let G := SimplicialObject.Data.toSimplicialFunctor
    (C := ModuleCat.{u} (Localization S))
  let bM :=
    (SimplicialObject.Data.toSimplicialFunctor_mapFunctorIso L).app
      (coefficientBarData M)
  let bN :=
    (SimplicialObject.Data.toSimplicialFunctor_mapFunctorIso L).app
      (coefficientBarData N)
  let dM := coefficientBarLocalizationDataIso S M
  let dN := coefficientBarLocalizationDataIso S N
  have hBridge :=
    (SimplicialObject.Data.toSimplicialFunctor_mapFunctorIso L).hom.naturality
      (coefficientBarDataMap α)
  change Functor.whiskerRight (coefficientBarSimplicialMap α) L ≫
      bN.hom = bM.hom ≫
        G.map ((SimplicialObject.Data.mapFunctor L).map
          (coefficientBarDataMap α)) at hBridge
  have hData := congrArg G.map
    (coefficientBarLocalizationDataIso_hom_naturality S α)
  rw [G.map_comp, G.map_comp] at hData
  change G.map ((SimplicialObject.Data.mapFunctor L).map
        (coefficientBarDataMap α)) ≫
      (G.mapIso dN).hom =
    (G.mapIso dM).hom ≫
      coefficientBarSimplicialMap (Functor.whiskerRight α L) at hData
  change Functor.whiskerRight (coefficientBarSimplicialMap α) L ≫
      (bN.hom ≫ (G.mapIso dN).hom) =
    (bM.hom ≫ (G.mapIso dM).hom) ≫
      coefficientBarSimplicialMap (Functor.whiskerRight α L)
  calc
    _ = (Functor.whiskerRight (coefficientBarSimplicialMap α) L ≫
          bN.hom) ≫ (G.mapIso dN).hom :=
      (Category.assoc _ _ _).symm
    _ = (bM.hom ≫ G.map
          ((SimplicialObject.Data.mapFunctor L).map
            (coefficientBarDataMap α))) ≫
        (G.mapIso dN).hom := by rw [hBridge]
    _ = bM.hom ≫
        (G.map ((SimplicialObject.Data.mapFunctor L).map
            (coefficientBarDataMap α)) ≫
          (G.mapIso dN).hom) := Category.assoc _ _ _
    _ = bM.hom ≫
        ((G.mapIso dM).hom ≫
          coefficientBarSimplicialMap
            (Functor.whiskerRight α L)) := by rw [hData]
    _ = (bM.hom ≫ (G.mapIso dM).hom) ≫
        coefficientBarSimplicialMap
          (Functor.whiskerRight α L) :=
      (Category.assoc _ _ _).symm

end CategoryTheory.CategoryHomology

end
