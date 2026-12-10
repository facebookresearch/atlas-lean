/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

public import
  MathlibExt.CategoryTheory.CategoryHomology.LocalizationSimplicialNaturality

/-!
# Naturality of localized coefficient-bar complexes

The simplicial localization comparison induces a natural comparison on
alternating coefficient-bar complexes.  Combining that square with the
natural inclusion and projection between normalized and alternating
Dold--Kan complexes proves naturality of the normalized-complex hom of the
localization homotopy equivalence.

This file does not apply homology and contains no forgetful comparison.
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
local notation "c" => ComplexShape.down ℕ

/-- The alternating coefficient-bar localization comparison is natural in
the coefficient system. -/
theorem coefficientBarComplexLocalizationIso_hom_naturality
    (α : M ⟶ N) :
    ((L).mapHomologicalComplex c).map
          ((AlgebraicTopology.alternatingFaceMapComplex
            (ModuleCat.{u} R)).map
              (coefficientBarSimplicialMap α)) ≫
        (coefficientBarComplexLocalizationIso S N).hom =
      (coefficientBarComplexLocalizationIso S M).hom ≫
        (AlgebraicTopology.alternatingFaceMapComplex
          (ModuleCat.{u} (Localization S))).map
            (coefficientBarSimplicialMap
              (Functor.whiskerRight α L)) := by
  let G := AlgebraicTopology.alternatingFaceMapComplex
    (ModuleCat.{u} (Localization S))
  let bM :=
    (AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso
      L).app (coefficientBarSimplicial M)
  let bN :=
    (AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso
      L).app (coefficientBarSimplicial N)
  let dM := coefficientBarLocalizationSimplicialIso S M
  let dN := coefficientBarLocalizationSimplicialIso S N
  have hBridge :=
    (AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso
      L).hom.naturality (coefficientBarSimplicialMap α)
  change ((L).mapHomologicalComplex c).map
        ((AlgebraicTopology.alternatingFaceMapComplex
          (ModuleCat.{u} R)).map (coefficientBarSimplicialMap α)) ≫
      bN.hom = bM.hom ≫
        G.map (Functor.whiskerRight
          (coefficientBarSimplicialMap α) L) at hBridge
  have hSimp := congrArg G.map
    (coefficientBarLocalizationSimplicialIso_hom_naturality S α)
  rw [G.map_comp, G.map_comp] at hSimp
  change G.map (Functor.whiskerRight
        (coefficientBarSimplicialMap α) L) ≫
      (G.mapIso dN).hom =
    (G.mapIso dM).hom ≫
      G.map (coefficientBarSimplicialMap
        (Functor.whiskerRight α L)) at hSimp
  change ((L).mapHomologicalComplex c).map
        ((AlgebraicTopology.alternatingFaceMapComplex
          (ModuleCat.{u} R)).map (coefficientBarSimplicialMap α)) ≫
      (bN.hom ≫ (G.mapIso dN).hom) =
    (bM.hom ≫ (G.mapIso dM).hom) ≫
      G.map (coefficientBarSimplicialMap
        (Functor.whiskerRight α L))
  calc
    _ = (((L).mapHomologicalComplex c).map
          ((AlgebraicTopology.alternatingFaceMapComplex
            (ModuleCat.{u} R)).map
              (coefficientBarSimplicialMap α)) ≫ bN.hom) ≫
        (G.mapIso dN).hom := (Category.assoc _ _ _).symm
    _ = (bM.hom ≫ G.map (Functor.whiskerRight
          (coefficientBarSimplicialMap α) L)) ≫
        (G.mapIso dN).hom := by rw [hBridge]
    _ = bM.hom ≫
        (G.map (Functor.whiskerRight
            (coefficientBarSimplicialMap α) L) ≫
          (G.mapIso dN).hom) := Category.assoc _ _ _
    _ = bM.hom ≫
        ((G.mapIso dM).hom ≫
          G.map (coefficientBarSimplicialMap
            (Functor.whiskerRight α L))) := by rw [hSimp]
    _ = (bM.hom ≫ (G.mapIso dM).hom) ≫
        G.map (coefficientBarSimplicialMap
          (Functor.whiskerRight α L)) :=
      (Category.assoc _ _ _).symm

/-- The hom of the normalized coefficient-bar localization homotopy
equivalence is natural in the coefficient system. -/
theorem normalizedCoefficientBarLocalizationHomotopyEquiv_hom_naturality
    (α : M ⟶ N) :
    ((L).mapHomologicalComplex c).map
          ((AlgebraicTopology.normalizedMooreComplex
            (ModuleCat.{u} R)).map
              (coefficientBarSimplicialMap α)) ≫
        (normalizedCoefficientBarLocalizationHomotopyEquiv S N).hom =
      (normalizedCoefficientBarLocalizationHomotopyEquiv S M).hom ≫
        (AlgebraicTopology.normalizedMooreComplex
          (ModuleCat.{u} (Localization S))).map
            (coefficientBarSimplicialMap
              (Functor.whiskerRight α L)) := by
  let LM := (L).mapHomologicalComplex c
  let barMap := coefficientBarSimplicialMap α
  let localizedBarMap := coefficientBarSimplicialMap
    (Functor.whiskerRight α L)
  let inclusionM : normalizedCoefficientBarComplex M ⟶
      coefficientBarComplex M :=
    AlgebraicTopology.inclusionOfMooreComplexMap
      (coefficientBarSimplicial M)
  let inclusionN : normalizedCoefficientBarComplex N ⟶
      coefficientBarComplex N :=
    AlgebraicTopology.inclusionOfMooreComplexMap
      (coefficientBarSimplicial N)
  let projectionM : coefficientBarComplex (M ⋙ L) ⟶
      normalizedCoefficientBarComplex (M ⋙ L) :=
    AlgebraicTopology.DoldKan.PInftyToNormalizedMooreComplex
      (coefficientBarSimplicial (M ⋙ L))
  let projectionN : coefficientBarComplex (N ⋙ L) ⟶
      normalizedCoefficientBarComplex (N ⋙ L) :=
    AlgebraicTopology.DoldKan.PInftyToNormalizedMooreComplex
      (coefficientBarSimplicial (N ⋙ L))
  let comparisonM := coefficientBarComplexLocalizationIso S M
  let comparisonN := coefficientBarComplexLocalizationIso S N
  have hInclusion :=
    (AlgebraicTopology.inclusionOfMooreComplex
      (ModuleCat.{u} R)).naturality barMap
  change (AlgebraicTopology.normalizedMooreComplex
      (ModuleCat.{u} R)).map barMap ≫ inclusionN =
    inclusionM ≫ (AlgebraicTopology.alternatingFaceMapComplex
      (ModuleCat.{u} R)).map barMap at hInclusion
  have hInclusionLocalized := congrArg LM.map hInclusion
  rw [LM.map_comp, LM.map_comp] at hInclusionLocalized
  have hAlternating :=
    coefficientBarComplexLocalizationIso_hom_naturality S α
  have hProjection :=
    AlgebraicTopology.DoldKan.PInftyToNormalizedMooreComplex_naturality
      localizedBarMap
  change (AlgebraicTopology.alternatingFaceMapComplex
      (ModuleCat.{u} (Localization S))).map localizedBarMap ≫
        projectionN =
    projectionM ≫ (AlgebraicTopology.normalizedMooreComplex
      (ModuleCat.{u} (Localization S))).map localizedBarMap at hProjection
  change LM.map
        ((AlgebraicTopology.normalizedMooreComplex
          (ModuleCat.{u} R)).map barMap) ≫
      (LM.map inclusionN ≫ comparisonN.hom ≫ projectionN) =
    (LM.map inclusionM ≫ comparisonM.hom ≫ projectionM) ≫
      (AlgebraicTopology.normalizedMooreComplex
        (ModuleCat.{u} (Localization S))).map localizedBarMap
  calc
    _ = (LM.map
          ((AlgebraicTopology.normalizedMooreComplex
            (ModuleCat.{u} R)).map barMap) ≫
          LM.map inclusionN) ≫ comparisonN.hom ≫ projectionN := by
      simp only [Category.assoc]
    _ = (LM.map inclusionM ≫
          LM.map ((AlgebraicTopology.alternatingFaceMapComplex
            (ModuleCat.{u} R)).map barMap)) ≫
          comparisonN.hom ≫ projectionN := by
      simpa only [Category.assoc] using
        hInclusionLocalized =≫ (comparisonN.hom ≫ projectionN)
    _ = LM.map inclusionM ≫
        (LM.map ((AlgebraicTopology.alternatingFaceMapComplex
            (ModuleCat.{u} R)).map barMap) ≫
          comparisonN.hom) ≫ projectionN := by
      simp only [Category.assoc]
    _ = LM.map inclusionM ≫
        (comparisonM.hom ≫
          (AlgebraicTopology.alternatingFaceMapComplex
            (ModuleCat.{u} (Localization S))).map localizedBarMap) ≫
          projectionN := by
      simpa only [Category.assoc] using
        LM.map inclusionM ≫= (hAlternating =≫ projectionN)
    _ = (LM.map inclusionM ≫ comparisonM.hom) ≫
        ((AlgebraicTopology.alternatingFaceMapComplex
            (ModuleCat.{u} (Localization S))).map localizedBarMap ≫
          projectionN) := by
      simp only [Category.assoc]
    _ = (LM.map inclusionM ≫ comparisonM.hom) ≫
        (projectionM ≫
          (AlgebraicTopology.normalizedMooreComplex
            (ModuleCat.{u} (Localization S))).map localizedBarMap) := by
      simpa only [Category.assoc] using
        (LM.map inclusionM ≫ comparisonM.hom) ≫= hProjection
    _ = (LM.map inclusionM ≫ comparisonM.hom ≫ projectionM) ≫
        (AlgebraicTopology.normalizedMooreComplex
          (ModuleCat.{u} (Localization S))).map localizedBarMap := by
      simp only [Category.assoc]

end CategoryTheory.CategoryHomology

end
