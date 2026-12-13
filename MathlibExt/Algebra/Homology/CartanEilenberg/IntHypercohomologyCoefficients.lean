/-
Copyright (c) Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntHypercohomologyFunctor
public import MathlibExt.Algebra.Homology.CartanEilenberg.IntSecondFamilyCoefficientFunctor

/-!
# Coefficients on the full-page functor of specified CE models

The actual total and tail mixed squares induce a natural transformation of
the full native spectral-sequence functors on a common structural domain.
Homology gives coefficient maps in every integer total degree, and native
page evaluation gives them at every page. The standard ordinary second-page
natural isomorphism retains these same coefficient maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂
open CategoryTheory.Abelian.SpectralObject

universe uC vC uD vD

namespace CochainComplex.SpecifiedCE

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]

private theorem diagramMixed (α : F ⟶ G)
    {K L : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)} (w : K ⟶ L)
    [(F.op.mapBicomplexInt K).HasTotal (.down ℤ)]
    [(G.op.mapBicomplexInt K).HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt L).HasTotal (.down ℤ)]
    [(G.op.mapBicomplexInt L).HasTotal (.down ℤ)] :
    ResolutionProductTailCoefficient.diagramMap L α ≫
        ResolutionProductTailComplexMorphism.diagramHom (G.op.mapBicomplexIntFunctor.map w) =
      ResolutionProductTailComplexMorphism.diagramHom (F.op.mapBicomplexIntFunctor.map w) ≫
        ResolutionProductTailCoefficient.diagramMap K α := by
  apply NatTrans.ext
  funext i
  induction i using WithBotTop.rec with
  | bot => simp only [ResolutionProductTailCoefficient.diagramMap,
      ResolutionProductTailComplexMorphism.diagramHom, NatTrans.comp_app, Category.id_comp]
  | coe i =>
      change ResolutionProductTailCoefficient.tailMap L α (-i) ≫
          dualResolutionTailHom (G.op.mapBicomplexIntFunctor.map w) (-i) =
        dualResolutionTailHom (F.op.mapBicomplexIntFunctor.map w) (-i) ≫
          ResolutionProductTailCoefficient.tailMap K α (-i)
      exact ResolutionProductTailCoefficient.tailMap_naturality α w (-i)
  | top =>
      change ResolutionProductTailCoefficient.totalMap L α ≫
          oppositeTotalMap (G.op.mapBicomplexIntFunctor.map w) =
        oppositeTotalMap (F.op.mapBicomplexIntFunctor.map w) ≫
          ResolutionProductTailCoefficient.totalMap K α
      exact ResolutionProductTailCoefficient.totalMap_naturality α w

private theorem sequenceMixed (α : F ⟶ G)
    {K L : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)} (w : K ⟶ L)
    [(F.op.mapBicomplexInt K).HasTotal (.down ℤ)]
    [(G.op.mapBicomplexInt K).HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt L).HasTotal (.down ℤ)]
    [(G.op.mapBicomplexInt L).HasTotal (.down ℤ)] :
    ResolutionProductTailCoefficient.spectralSequenceMap L α ≫
      ResolutionProductTailComplexMorphism.spectralSequenceHom (G.op.mapBicomplexIntFunctor.map w) =
      ResolutionProductTailComplexMorphism.spectralSequenceHom (F.op.mapBicomplexIntFunctor.map w) ≫
        ResolutionProductTailCoefficient.spectralSequenceMap K α := by
  let LF := F.op.mapBicomplexInt L
  let KG := G.op.mapBicomplexInt K
  have h := congrArg (fun η => (ofMonicComplexDiagramMap
    (fun f => LF.dualResolutionTailEIntFunctor_map_mono f)
    (fun f => KG.dualResolutionTailEIntFunctor_map_mono f) η).spectralSequenceMap
      coreE₁DecreasingCohomological) (diagramMixed α w)
  simpa only [ResolutionProductTailCoefficient.spectralSequenceMap,
    ResolutionProductTailCoefficient.spectralObjectMap,
    ResolutionProductTailComplexMorphism.spectralSequenceHom,
    ResolutionProductTailComplexMorphism.spectralObjectHom,
    ofMonicComplexDiagramMap_comp
      (fun f => LF.dualResolutionTailEIntFunctor_map_mono f)
      (fun f => (G.op.mapBicomplexInt L).dualResolutionTailEIntFunctor_map_mono f)
      (fun f => KG.dualResolutionTailEIntFunctor_map_mono f)
      (ResolutionProductTailCoefficient.diagramMap L α)
      (ResolutionProductTailComplexMorphism.diagramHom (G.op.mapBicomplexIntFunctor.map w)),
    ofMonicComplexDiagramMap_comp
      (fun f => LF.dualResolutionTailEIntFunctor_map_mono f)
      (fun f => (F.op.mapBicomplexInt K).dualResolutionTailEIntFunctor_map_mono f)
      (fun f => KG.dualResolutionTailEIntFunctor_map_mono f)
      (ResolutionProductTailComplexMorphism.diagramHom (F.op.mapBicomplexIntFunctor.map w))
      (ResolutionProductTailCoefficient.diagramMap K α),
    CategoryTheory.Abelian.SpectralObject.Hom.spectralSequenceMap_comp] using h

variable (P : ObjectProperty (Models C))
  [∀ X : P.FullSubcategory, (F.op.mapBicomplexInt X.obj.resolution.bicomplex).HasTotal (.down ℤ)]
  [∀ X : P.FullSubcategory, (G.op.mapBicomplexInt X.obj.resolution.bicomplex).HasTotal (.down ℤ)]

/-- Coefficient maps are natural for the same original chosen-total model functors. -/
def totalCoefficient (α : F ⟶ G) : totalFunctor P F ⟶ totalFunctor P G where
  app X := ResolutionProductTailCoefficient.totalMap X.obj.resolution.bicomplex α
  naturality X Y f := (ResolutionProductTailCoefficient.totalMap_naturality α (lift f.hom)).symm

/-- The actual mixed tail/total squares give a natural transformation of FULL spectral sequences. -/
def fullSequenceCoefficient (α : F ⟶ G) :
    fullSpectralSequenceFunctor P F ⟶ fullSpectralSequenceFunctor P G where
  app X := ResolutionProductTailCoefficient.spectralSequenceMap X.obj.resolution.bicomplex α
  naturality X Y f := (sequenceMixed α (lift f.hom)).symm

/-- Native homology retains coefficient naturality in every integer total degree. -/
def hypercohomologyCoefficient (α : F ⟶ G) (n : ℤ) :
    hypercohomologyDegreeFunctor P F n ⟶ hypercohomologyDegreeFunctor P G n :=
  Functor.whiskerRight (totalCoefficient P α) (HomologicalComplex.homologyFunctor D (.up ℤ) n)

/-- Evaluation retains coefficient naturality at every genuine page and bidegree. -/
def pageCoefficient (α : F ⟶ G) (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ) :
    pageTermFunctor P F r hr pq ⟶ pageTermFunctor P G r hr pq :=
  Functor.whiskerRight (fullSequenceCoefficient P α)
    (CategoryTheory.SpectralSequence.pageFunctor D
      (fun s => ComplexShape.up' ((s, 1 - s) : ℤ × ℤ)) 1 r hr ⋙
        HomologicalComplex.eval D (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)) pq)

variable [HasInjectiveResolutions C]

/-- Ordinary derivation retains the same coefficient transformation on original cohomology. -/
def ordinaryCoefficient (α : F ⟶ G) (p : ℕ) (q : ℤ) :
    ordinaryDegreeFunctor P F p q ⟶ ordinaryDegreeFunctor P G p q :=
  Functor.whiskerLeft (P.ι ⋙ complexFunctor C ⋙ HomologicalComplex.homologyFunctor C (.up ℤ) q)
    (NatTrans.rightDerived α p)

/-- The constructed standard page-two natural isomorphism is also natural in coefficients. -/
theorem secondPageNatIso_coefficient (α : F ⟶ G) (p : ℕ) (q : ℤ) :
    pageCoefficient P α 2 (by omega) ((p : ℤ), q) ≫ (secondPageNatIso P G p q).hom =
      (secondPageNatIso P F p q).hom ≫ ordinaryCoefficient P α p q := by
  apply NatTrans.ext
  funext X
  exact
    CochainComplex.InjectiveCartanEilenbergResolutionInt.secondFamilyPageTwoDerivedIso_naturality
      X.obj.resolution α p q

end CochainComplex.SpecifiedCE
