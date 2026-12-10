/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralObject.FilteredComplex

/-!
# Maps of the quotient spectral object of an actual complex diagram

A natural transformation of monomorphic complex diagrams maps every original
interval quotient and its short exact sequence. Native connecting-map
naturality then gives a morphism of the same quotient spectral objects.
No page, convergence or cohomology comparison is supplied as a premise.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

universe u v uI vI

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type uI} [Category.{vI} ι] {F G H : ι ⥤ C}

/-- A diagram map induces the canonical map of each actual interval cokernel. -/
def intervalQuotientDiagramMap (φ : F ⟶ G) :
    intervalQuotientFunctor F ⟶ intervalQuotientFunctor G where
  app S := cokernel.map (F.map S.hom) (G.map S.hom)
    (φ.app (S.obj' 0)) (φ.app (S.obj' 1)) (φ.naturality S.hom)
  naturality S T a := by
    apply (cancel_epi (cokernel.π (F.map S.hom))).1
    simp only [intervalQuotientFunctor, Category.assoc, cokernel.map,
      cokernel.π_desc_assoc, cokernel.π_desc, ComposableArrows.app']
    simpa only [Category.assoc] using congrArg (fun z => z ≫ cokernel.π (G.map T.hom))
      (φ.naturality (ComposableArrows.app' a 1))

/-- The interval map retains the original upper-endpoint quotient projection. -/
@[reassoc (attr := simp)]
theorem intervalQuotientDiagramMap_π (φ : F ⟶ G) (S : ComposableArrows ι 1) :
    cokernel.π (F.map S.hom) ≫ (intervalQuotientDiagramMap φ).app S =
      φ.app (S.obj' 1) ≫ cokernel.π (G.map S.hom) := by
  simp only [intervalQuotientDiagramMap, cokernel.map, cokernel.π_desc]

@[simp]
theorem intervalQuotientDiagramMap_id (F : ι ⥤ C) :
    intervalQuotientDiagramMap (𝟙 F) = 𝟙 (intervalQuotientFunctor F) := by
  ext S
  apply (cancel_epi (cokernel.π (F.map S.hom))).1
  simp only [intervalQuotientDiagramMap_π, NatTrans.id_app,
    Category.id_comp, Category.comp_id]

@[reassoc (attr := simp)]
theorem intervalQuotientDiagramMap_comp (φ : F ⟶ G) (ψ : G ⟶ H) :
    intervalQuotientDiagramMap (φ ≫ ψ) =
      intervalQuotientDiagramMap φ ≫ intervalQuotientDiagramMap ψ := by
  ext S
  apply (cancel_epi (cokernel.π (F.map S.hom))).1
  simp only [NatTrans.comp_app, Category.assoc,
    intervalQuotientDiagramMap_π, intervalQuotientDiagramMap_π_assoc]

/-- The original three interval quotients form a morphism of short complexes. -/
def intervalQuotientSequenceDiagramMap (φ : F ⟶ G) (S : ComposableArrows ι 2) :
    intervalQuotientSequence F S ⟶ intervalQuotientSequence G S where
  τ₁ := (intervalQuotientDiagramMap φ).app (mk₁ (S.map' 0 1))
  τ₂ := (intervalQuotientDiagramMap φ).app (mk₁ (S.map' 0 2))
  τ₃ := (intervalQuotientDiagramMap φ).app (mk₁ (S.map' 1 2))
  comm₁₂ := by
    apply (cancel_epi (cokernel.π (F.map (S.map' 0 1)))).1
    simp only [intervalQuotientSequence, Abelian.cokernelTriangleSequence,
      intervalQuotientDiagramMap, ComposableArrows.mk₁, ComposableArrows.Mk₁.map,
      ComposableArrows.hom, ComposableArrows.obj', Category.assoc,
      cokernel.map, cokernel.π_desc_assoc, cokernel.π_desc, Category.id_comp]
    simpa only [Category.assoc] using congrArg (fun z => z ≫ cokernel.π (G.map (S.map' 0 2)))
      (φ.naturality (S.map' 1 2)).symm
  comm₂₃ := by
    apply (cancel_epi (cokernel.π (F.map (S.map' 0 2)))).1
    simp only [intervalQuotientSequence, Abelian.cokernelTriangleSequence,
      intervalQuotientDiagramMap, ComposableArrows.mk₁, ComposableArrows.Mk₁.map,
      ComposableArrows.hom, ComposableArrows.obj', Category.assoc,
      cokernel.map, cokernel.π_desc_assoc, cokernel.π_desc, Category.id_comp]

variable {F G H : ι ⥤ CochainComplex C ℤ}

/-- A map of monomorphic diagrams gives the actual native quotient
spectral-object morphism, with its original connecting maps. -/
def ofMonicComplexDiagramMap (φ : F ⟶ G)
    (hF : ∀ {i j : ι} (f : i ⟶ j), Mono (F.map f))
    (hG : ∀ {i j : ι} (f : i ⟶ j), Mono (G.map f)) :
    ofMonicComplexDiagram F hF ⟶ ofMonicComplexDiagram G hG where
  hom n := whiskerRight (intervalQuotientDiagramMap φ)
    (HomologicalComplex.homologyFunctor C (.up ℤ) n)
  comm n n' hn f g := by
    change (intervalQuotientSequence_shortExact F hF (mk₂ f g)).δ n n' hn ≫
        HomologicalComplex.homologyMap
          (intervalQuotientSequenceDiagramMap φ (mk₂ f g)).τ₁ n' =
      HomologicalComplex.homologyMap
          (intervalQuotientSequenceDiagramMap φ (mk₂ f g)).τ₃ n ≫
        (intervalQuotientSequence_shortExact G hG (mk₂ f g)).δ n n' hn
    exact HomologicalComplex.HomologySequence.δ_naturality
      (intervalQuotientSequenceDiagramMap φ (mk₂ f g))
      (intervalQuotientSequence_shortExact F hF (mk₂ f g))
      (intervalQuotientSequence_shortExact G hG (mk₂ f g)) n n' hn

/-- Each component is homology of the actual interval quotient map. -/
@[simp]
theorem ofMonicComplexDiagramMap_hom_app (φ : F ⟶ G)
    (hF : ∀ {i j : ι} (f : i ⟶ j), Mono (F.map f))
    (hG : ∀ {i j : ι} (f : i ⟶ j), Mono (G.map f))
    (n : ℤ) (S : ComposableArrows ι 1) :
    ((ofMonicComplexDiagramMap φ hF hG).hom n).app S =
      HomologicalComplex.homologyMap ((intervalQuotientDiagramMap φ).app S) n := rfl

@[simp]
theorem ofMonicComplexDiagramMap_id (F : ι ⥤ CochainComplex C ℤ)
    (hF : ∀ {i j : ι} (f : i ⟶ j), Mono (F.map f)) :
    ofMonicComplexDiagramMap (𝟙 F) hF hF = 𝟙 _ := by
  ext n S
  change HomologicalComplex.homologyMap ((intervalQuotientDiagramMap (𝟙 F)).app S) n = 𝟙 _
  rw [intervalQuotientDiagramMap_id]
  exact HomologicalComplex.homologyMap_id _ _

@[reassoc (attr := simp)]
theorem ofMonicComplexDiagramMap_comp (φ : F ⟶ G) (ψ : G ⟶ H)
    (hF : ∀ {i j : ι} (f : i ⟶ j), Mono (F.map f))
    (hG : ∀ {i j : ι} (f : i ⟶ j), Mono (G.map f))
    (hH : ∀ {i j : ι} (f : i ⟶ j), Mono (H.map f)) :
    ofMonicComplexDiagramMap (φ ≫ ψ) hF hH =
      ofMonicComplexDiagramMap φ hF hG ≫ ofMonicComplexDiagramMap ψ hG hH := by
  ext n S
  change HomologicalComplex.homologyMap ((intervalQuotientDiagramMap (φ ≫ ψ)).app S) n =
    HomologicalComplex.homologyMap ((intervalQuotientDiagramMap φ).app S) n ≫
      HomologicalComplex.homologyMap ((intervalQuotientDiagramMap ψ).app S) n
  rw [intervalQuotientDiagramMap_comp]
  exact HomologicalComplex.homologyMap_comp _ _ _

end CategoryTheory.Abelian.SpectralObject
