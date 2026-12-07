/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.PartialTotalHasSpectralSequence
public import MathlibExt.Algebra.Homology.PartialTotalCoordinates
public import MathlibExt.CategoryTheory.Functor.NonnegativeEIntNaturality
public import MathlibExt.CategoryTheory.Triangulated.SpectralObjectPrecompNaturality
public import MathlibExt.Algebra.Homology.GenericSpectralSequenceMapCompatibility

/-!
# Spectral-sequence maps of first-quadrant partial totals
Graph: new
Place: CategoryTheory/homological-algebra/complexes-and-homology

A bicomplex map commutes with each finite partial-total inclusion. It
therefore maps the completed cochain filtration, its mapping-cone spectral
object and the spectral sequence attached to the increasing homological
core. Every page map is the map induced by the original bicomplex map.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  {B B' : HomologicalComplex₂ C (.down ℕ) (.down ℕ)}

/-- Stagewise partial-total maps commute with the inclusions into the full totals. -/
lemma partialTotalHom_comp_inclusion (φ : B ⟶ B') (p : ℕ) :
    B.partialTotalHom φ p ≫ B'.partialTotalι p =
      B.partialTotalι p ≫ HomologicalComplex₂.total.map φ (.down ℕ) := by
  apply B.partialTotal_hom_ext p
  intro i j n h
  simp only [HomologicalComplex.comp_f, Category.assoc]
  rw [← Category.assoc, B.partialTotalComponent_naturality,
    Category.assoc, B'.partialTotalComponent_comp_partialTotalι,
    B.partialTotalComponent_comp_partialTotalι, HomologicalComplex₂.ιTotal_map]

/-- The map of completed integer filtrations associated to a bicomplex map. -/
def partialTotalEIntFiltrationMap (φ : B ⟶ B') :
    B.partialTotalEIntFiltration ⟶ B'.partialTotalEIntFiltration :=
  CategoryTheory.Functor.nonnegativeEIntExtensionMap
    B.partialTotalToTotal B'.partialTotalToTotal (B.partialTotalFunctorMap φ)
    (HomologicalComplex₂.total.map φ (.down ℕ)) (fun p => by
      simpa only [partialTotalToTotal_app, partialTotalFunctorMap_app] using
        (partialTotalHom_comp_inclusion φ p))

/-- The map of the cochain filtrations used by the mapping-cone spectral objects. -/
def partialTotalCochainFiltrationMap (φ : B ⟶ B') :
    B.partialTotalCochainFiltration ⟶ B'.partialTotalCochainFiltration :=
  Functor.whiskerRight (partialTotalEIntFiltrationMap φ)
    (ComplexShape.embeddingDownNat.extendFunctor C)

/-- The morphism of mapping-cone spectral objects induced by the same filtration map. -/
def partialTotalSpectralObjectMap (φ : B ⟶ B') :
    B.partialTotalSpectralObject ⟶ B'.partialTotalSpectralObject :=
  (CategoryTheory.Triangulated.SpectralObject.mapHomologicalFunctorFunctor
    (HomotopyCategory.homologyFunctor C (.up ℤ) 0) EInt).map
      (CategoryTheory.Triangulated.SpectralObject.precompNatTrans
        (HomotopyCategory.spectralObjectMappingCone C) (partialTotalCochainFiltrationMap φ))

local notation "core" => CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat

/-- The map of the native spectral sequences attached to the partial totals. -/
def partialTotalSpectralSequenceMap (φ : B ⟶ B') :
    B.partialTotalSpectralObject.spectralSequence core ⟶
      B'.partialTotalSpectralObject.spectralSequence core :=
  (partialTotalSpectralObjectMap φ).spectralSequenceMap core

end HomologicalComplex₂
