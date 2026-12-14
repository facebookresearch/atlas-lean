/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ResolutionProductTailCoefficientMaps

/-!
# Functoriality of the original product-total coefficient sequence maps

The existing coefficient filtration transformation preserves identities
and composition. Consequently its original native spectral-sequence maps
form a functor for any diagram of additive coefficient functors whose actual
mapped bicomplex totals exist. No new spectral sequence is constructed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

universe u v uD vD uJ vJ

namespace HomologicalComplex₂.ResolutionProductTailCoefficient

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (P : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ))

@[simp]
theorem bicomplexMap_id (F : C ⥤ D) [F.Additive] :
    bicomplexMap P (𝟙 F) = 𝟙 (mapBicomplex F.op P) := by
  simp only [bicomplexMap, NatTrans.op_id, NatTrans.mapHomologicalComplex_id, NatTrans.id_app]

@[simp]
theorem bicomplexMap_comp {F G E : C ⥤ D} [F.Additive] [G.Additive] [E.Additive]
    (α : F ⟶ G) (β : G ⟶ E) :
    bicomplexMap P (α ≫ β) = bicomplexMap P β ≫ bicomplexMap P α := by
  simp only [bicomplexMap, NatTrans.op_comp, NatTrans.mapHomologicalComplex_comp,
    NatTrans.comp_app]

@[simp]
theorem diagramMap_id (F : C ⥤ D) [F.Additive]
    [(mapBicomplex F.op P).HasTotal (.down ℤ)] :
    diagramMap P (𝟙 F) = 𝟙 (mapBicomplex F.op P).dualResolutionTailEIntFunctor := by
  apply NatTrans.ext
  funext i
  induction i using WithBotTop.rec
  all_goals simp only [diagramMap, NatTrans.id_app, tailMap, totalMap,
    bicomplexMap_id, dualResolutionTailHom_id, oppositeTotalMap_id]

@[simp]
theorem diagramMap_comp {F G E : C ⥤ D} [F.Additive] [G.Additive] [E.Additive]
    [(mapBicomplex F.op P).HasTotal (.down ℤ)]
    [(mapBicomplex G.op P).HasTotal (.down ℤ)]
    [(mapBicomplex E.op P).HasTotal (.down ℤ)] (α : F ⟶ G) (β : G ⟶ E) :
    diagramMap P (α ≫ β) = diagramMap P α ≫ diagramMap P β := by
  apply NatTrans.ext
  funext i
  induction i using WithBotTop.rec
  all_goals simp only [diagramMap, NatTrans.comp_app, tailMap, totalMap,
    bicomplexMap_comp, dualResolutionTailHom_comp, oppositeTotalMap_comp, Category.id_comp]

@[simp]
theorem spectralSequenceMap_id (F : C ⥤ D) [F.Additive]
    [(mapBicomplex F.op P).HasTotal (.down ℤ)] :
    spectralSequenceMap P (𝟙 F) = 𝟙 (mapBicomplex F.op P).dualResolutionTailSpectralSequence := by
  simp only [spectralSequenceMap, spectralObjectMap, diagramMap_id,
    CategoryTheory.Abelian.SpectralObject.ofMonicComplexDiagramMap_id,
    CategoryTheory.Abelian.SpectralObject.Hom.spectralSequenceMap_id]

@[simp]
theorem spectralSequenceMap_comp {F G E : C ⥤ D} [F.Additive] [G.Additive] [E.Additive]
    [(mapBicomplex F.op P).HasTotal (.down ℤ)]
    [(mapBicomplex G.op P).HasTotal (.down ℤ)]
    [(mapBicomplex E.op P).HasTotal (.down ℤ)] (α : F ⟶ G) (β : G ⟶ E) :
    spectralSequenceMap P (α ≫ β) = spectralSequenceMap P α ≫ spectralSequenceMap P β := by
  simp only [spectralSequenceMap, spectralObjectMap, diagramMap_comp,
    CategoryTheory.Abelian.SpectralObject.ofMonicComplexDiagramMap_comp,
    CategoryTheory.Abelian.SpectralObject.Hom.spectralSequenceMap_comp]

/-- Actual coefficient maps form a diagram of the original full native spectral sequences. -/
def coefficientSpectralSequenceDiagram {J : Type uJ} [Category.{vJ} J]
    (A : J ⥤ (C ⥤ D)) [∀ j, (A.obj j).Additive]
    [∀ j, (mapBicomplex (A.obj j).op P).HasTotal (.down ℤ)] :
    J ⥤ SpectralSequence D (fun r => ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)) 1 where
  obj j := (mapBicomplex (A.obj j).op P).dualResolutionTailSpectralSequence
  map f := spectralSequenceMap P (A.map f)
  map_id j := by rw [A.map_id, spectralSequenceMap_id]
  map_comp f g := by rw [A.map_comp, spectralSequenceMap_comp]

/-- Native page evaluation and forgetting its differential give the actual second-page families. -/
def coefficientSecondPageFamilyDiagram {J : Type uJ} [Category.{vJ} J]
    (A : J ⥤ (C ⥤ D)) [∀ j, (A.obj j).Additive]
    [∀ j, (mapBicomplex (A.obj j).op P).HasTotal (.down ℤ)] :
    J ⥤ GradedObject (ℤ × ℤ) D :=
  coefficientSpectralSequenceDiagram P A ⋙ SpectralSequence.pageFunctor D
      (fun r => ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)) 1 2 (by omega) ⋙
    forget D (ComplexShape.up' ((2, 1 - 2) : ℤ × ℤ))

end HomologicalComplex₂.ResolutionProductTailCoefficient
