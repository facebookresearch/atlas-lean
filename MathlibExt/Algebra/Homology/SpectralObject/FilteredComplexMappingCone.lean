/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralObject.FilteredComplex
public import MathlibExt.Algebra.Homology.MappingConeCokernelConnecting
public import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
public import Mathlib.Algebra.Homology.HomotopyCategory.SpectralObject

/-!
# Comparing quotient and mapping-cone spectral objects

A monomorphic cochain diagram has interval quotients and also the spectral object built
by precomposition of Mathlib's mapping-cone spectral object. The cone-to-cokernel maps are
quasi-isomorphisms on the intervals. They assemble to an isomorphism of spectral objects.
The connecting square follows from native mapping-cone triangle naturality and the native
short-exact connecting-map comparison, with the same sign on both sides.

The object, morphism and index universes are independent. The mapping-cone object itself
requires no monicity; monicity is used only for its comparison with the quotient object.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open CategoryTheory.ComposableArrows

universe u v uI vI

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type u} [Category.{v} C] [Abelian C]

private abbrev cokernelComplexSequence {K L : CochainComplex C ℤ} (f : K ⟶ L) :=
  ShortComplex.cokernelSequence f

private theorem cokernelComplexSequence_shortExact {K L : CochainComplex C ℤ}
    (f : K ⟶ L) [Mono f] : (cokernelComplexSequence f).ShortExact where
  exact := ShortComplex.exact_cokernel f
  mono_f := by change Mono f; infer_instance
  epi_g := by change Epi (cokernel.π f); infer_instance

private abbrev coneCokernelDesc {K L : CochainComplex C ℤ} (f : K ⟶ L) :=
  CochainComplex.mappingCone.descShortComplex (ShortComplex.cokernelSequence f)

section Diagram

variable {ι : Type uI} [Category.{vI} ι]

private abbrev diagramConeFunctor (F : ι ⥤ CochainComplex C ℤ) :
    ComposableArrows ι 1 ⥤ CochainComplex C ℤ :=
  F.mapComposableArrows 1 ⋙ HomotopyCategory.composableArrowsFunctor C

private abbrev canonicalDiagramSpectralObject (F : ι ⥤ CochainComplex C ℤ) :
    SpectralObject C ι :=
  ((HomotopyCategory.spectralObjectMappingCone C).precomp F).mapHomologicalFunctor
    (HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0)

private def diagramConeDesc (F : ι ⥤ CochainComplex C ℤ) :
    diagramConeFunctor F ⟶ intervalQuotientFunctor F where
  app S := coneCokernelDesc (F.map S.hom)
  naturality S T φ := by
    let γ : cokernelComplexSequence (F.map S.hom) ⟶
        cokernelComplexSequence (F.map T.hom) :=
      { τ₁ := F.map (ComposableArrows.app' φ 0)
        τ₂ := F.map (ComposableArrows.app' φ 1)
        τ₃ := (intervalQuotientFunctor F).map φ
        comm₁₂ := by
          have h : F.map S.hom ≫ F.map (ComposableArrows.app' φ 1) =
              F.map (ComposableArrows.app' φ 0) ≫ F.map T.hom :=
            (F.map_comp _ _).symm.trans
              ((F.congr_map (ComposableArrows.naturality' φ 0 1)).trans (F.map_comp _ _))
          exact h.symm
        comm₂₃ := (intervalQuotientFunctor_π_map F φ).symm }
    exact CochainComplex.mappingCone.descShortComplex_naturality γ

private def diagramConeHomologyIso (F : ι ⥤ CochainComplex C ℤ)
    (hF : ∀ {i j : ι} (f : i ⟶ j), Mono (F.map f)) (n : ℤ) :
    (canonicalDiagramSpectralObject F).H n ≅ (ofMonicComplexDiagram F hF).H n := by
  let Hn := HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n
  let e : diagramConeFunctor F ⋙ Hn ≅ intervalQuotientFunctor F ⋙ Hn :=
    NatIso.ofComponents (fun S => by
      letI instMonoInterval : Mono (F.map S.hom) := hF S.hom
      letI instQuasiIsoDesc : HomologicalComplex.QuasiIso ((diagramConeDesc F).app S) :=
        CochainComplex.mappingCone.quasiIso_descShortComplex
          (cokernelComplexSequence_shortExact (F.map S.hom))
      letI instIsoHomologyDesc : IsIso (Hn.map ((diagramConeDesc F).app S)) :=
        (HomologicalComplex.quasiIsoAt_iff_isIso_homologyMap _ n).mp inferInstance
      exact asIso (Hn.map ((diagramConeDesc F).app S))) (by
        intro S T φ
        have h := congrArg Hn.map ((diagramConeDesc F).naturality φ)
        simpa only [CategoryTheory.Functor.map_comp] using h)
  exact Functor.isoWhiskerLeft (diagramConeFunctor F)
    (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n) ≪≫ e

private def mappedIntervalConeIso (F : ι ⥤ CochainComplex C ℤ)
    {i j : ι} (f : i ⟶ j) :
    (diagramConeFunctor F).obj (mk₁ f) ≅ CochainComplex.mappingCone (F.map f) :=
  (HomotopyCategory.composableArrowsFunctor C).mapIso
    (F.mapComposableArrowsObjMk₁Iso f)

private theorem canonicalDiagram_delta_transport (F : ι ⥤ CochainComplex C ℤ)
    {i j k : ι} (f : i ⟶ j) (g : j ⟶ k) (n n' : ℤ) (hn : n + 1 = n') :
    ((HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0).shift n).map
        ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map (mappedIntervalConeIso F g).inv) ≫
      (canonicalDiagramSpectralObject F).δ f g n n' hn ≫
      ((HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0).shift n').map
        ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map (mappedIntervalConeIso F f).hom) =
    (HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0).homologySequenceδ
      ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).mapTriangle.obj
        (CochainComplex.mappingConeCompTriangle (F.map f) (F.map g))) n n' hn := by
  let S := HomotopyCategory.spectralObjectMappingCone C
  let H0 := HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0
  have hδ : (S.precomp F).δ f g = S.ω₁.map (F.mapComposableArrowsObjMk₁Iso g).hom ≫
      S.δ'.app ((F.mapComposableArrows 2).obj (mk₂ f g)) ≫
        (S.ω₁.map (F.mapComposableArrowsObjMk₁Iso f).inv)⟦(1 : ℤ)⟧' := rfl
  have hmid : S.δ'.app ((F.mapComposableArrows 2).obj (mk₂ f g)) =
      ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).mapTriangle.obj
        (CochainComplex.mappingConeCompTriangle (F.map f) (F.map g))).mor₃ := by
    dsimp only [S, HomotopyCategory.spectralObjectMappingCone, Functor.mapComposableArrows,
      ComposableArrows.mk₂, ComposableArrows.map', ComposableArrows.Precomp.map]
    rfl
  rw [Triangulated.SpectralObject.mapHomologicalFunctor_δ]
  dsimp only [Functor.homologySequenceδ, Triangulated.SpectralObject.triangle]
  rw [hδ, hmid, H0.shiftMap_comp', H0.shiftMap_comp]
  simp only [mappedIntervalConeIso, HomotopyCategory.spectralObjectMappingCone,
    Functor.mapIso_hom, Functor.mapIso_inv, Category.assoc, ← Functor.map_comp_assoc,
    Iso.inv_hom_id, Functor.map_id, Category.id_comp, Category.comp_id]

private theorem diagramConeDesc_transport (F : ι ⥤ CochainComplex C ℤ)
    {i j : ι} (f : i ⟶ j) :
    (mappedIntervalConeIso F f).inv ≫ (diagramConeDesc F).app (mk₁ f) =
      coneCokernelDesc (F.map f) := by
  let γ := F.mapComposableArrowsObjMk₁Iso f
  have h := (diagramConeDesc (𝟭 (CochainComplex C ℤ))).naturality γ.hom
  have hq : (intervalQuotientFunctor (𝟭 (CochainComplex C ℤ))).map γ.hom =
      𝟙 (cokernel (F.map f)) := by
    apply (cancel_epi (cokernel.π (F.map f))).mp
    simp only [intervalQuotientFunctor, γ, Functor.mapComposableArrowsObjMk₁Iso,
      ComposableArrows.isoMk₁, cokernel.map, cokernel.π_desc, Iso.refl_hom,
      Category.id_comp, Category.comp_id]
  have hc : (mappedIntervalConeIso F f).hom ≫ coneCokernelDesc (F.map f) =
      (diagramConeDesc F).app (mk₁ f) := by
    simpa only [diagramConeFunctor, diagramConeDesc, coneCokernelDesc, hq,
      Category.comp_id, mappedIntervalConeIso] using h
  calc
    _ = (mappedIntervalConeIso F f).inv ≫
        ((mappedIntervalConeIso F f).hom ≫ coneCokernelDesc (F.map f)) :=
      congrArg (fun q => (mappedIntervalConeIso F f).inv ≫ q) hc.symm
    _ = _ := (mappedIntervalConeIso F f).inv_hom_id_assoc _

private theorem diagramConeHomologyIso_transport (F : ι ⥤ CochainComplex C ℤ)
    (hF : ∀ {i j : ι} (f : i ⟶ j), Mono (F.map f))
    {i j : ι} (f : i ⟶ j) (n : ℤ) :
    ((HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0).shift n).map
        ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map (mappedIntervalConeIso F f).inv) ≫
        (diagramConeHomologyIso F hF n).hom.app (mk₁ f) =
      (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n).hom.app
          (CochainComplex.mappingCone (F.map f)) ≫
        HomologicalComplex.homologyMap (coneCokernelDesc (F.map f)) n := by
  let e := mappedIntervalConeIso F f
  have h := (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n).hom.naturality e.inv
  dsimp only [diagramConeHomologyIso, Functor.isoWhiskerLeft]
  simp only [NatTrans.comp_app, Iso.app_hom, asIso_hom,
    Category.assoc, ← h, ← HomologicalComplex.homologyMap_comp_assoc,
    diagramConeDesc_transport]

private theorem rawHomotopyBoundary_quotientComparison {K L M : CochainComplex C ℤ}
    (f : K ⟶ L) (g : L ⟶ M) (h : K ⟶ M) (w : f ≫ g = h) [Mono g]
    (n n' : ℤ) (hn : n + 1 = n') :
    (HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0).homologySequenceδ
        ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).mapTriangle.obj
          (CochainComplex.mappingConeCompTriangle f g)) n n' hn ≫
        ((HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n').hom.app
          (CochainComplex.mappingCone f) ≫ HomologicalComplex.homologyMap (coneCokernelDesc f) n') =
      ((HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n).hom.app
          (CochainComplex.mappingCone g) ≫ HomologicalComplex.homologyMap (coneCokernelDesc g) n) ≫
        (Abelian.cokernelTriangleSequence_shortExact f g h w).δ n n' hn := by
  subst h
  simpa only [Category.assoc, coneCokernelDesc] using
    CochainComplex.mappingCone.homologySequenceδ_cokernelComp f g n n' hn

private theorem diagramConeHomologyIso_delta (F : ι ⥤ CochainComplex C ℤ)
    (hF : ∀ {i j : ι} (f : i ⟶ j), Mono (F.map f))
    {i j k : ι} (f : i ⟶ j) (g : j ⟶ k) (n n' : ℤ) (hn : n + 1 = n') :
    (canonicalDiagramSpectralObject F).δ f g n n' hn ≫
        (diagramConeHomologyIso F hF n').hom.app (mk₁ f) =
      (diagramConeHomologyIso F hF n).hom.app (mk₁ g) ≫
        (ofMonicComplexDiagram F hF).δ f g n n' hn := by
  let H0 := HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0
  let QF := HomotopyCategory.quotient C (ComplexShape.up ℤ)
  let ef := (QF.mapIso (mappedIntervalConeIso F f))
  let eg := (QF.mapIso (mappedIntervalConeIso F g))
  let uf := (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n').hom.app
      (CochainComplex.mappingCone (F.map f)) ≫
      HomologicalComplex.homologyMap (coneCokernelDesc (F.map f)) n'
  let ug := (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n).hom.app
      (CochainComplex.mappingCone (F.map g)) ≫
      HomologicalComplex.homologyMap (coneCokernelDesc (F.map g)) n
  have ht := canonicalDiagram_delta_transport F f g n n' hn
  have hf : (H0.shift n').map ef.inv ≫
      (diagramConeHomologyIso F hF n').hom.app (mk₁ f) = uf :=
    diagramConeHomologyIso_transport F hF f n'
  have hg : (H0.shift n).map eg.inv ≫
      (diagramConeHomologyIso F hF n).hom.app (mk₁ g) = ug :=
    diagramConeHomologyIso_transport F hF g n
  letI instMonoMappedSecond : Mono (F.map g) := hF g
  have hraw : H0.homologySequenceδ
      (QF.mapTriangle.obj (CochainComplex.mappingConeCompTriangle (F.map f) (F.map g)))
      n n' hn ≫ uf = ug ≫ (ofMonicComplexDiagram F hF).δ f g n n' hn :=
    rawHomotopyBoundary_quotientComparison (F.map f) (F.map g) (F.map (f ≫ g))
      (F.map_comp f g).symm n n' hn
  apply (cancel_epi ((H0.shift n).map eg.inv)).mp
  have hRound : (H0.shift n').map ef.hom ≫ (H0.shift n').map ef.inv = 𝟙 _ := by
    calc
      _ = (H0.shift n').map (ef.hom ≫ ef.inv) := ((H0.shift n').map_comp _ _).symm
      _ = (H0.shift n').map (𝟙 _) := congrArg ((H0.shift n').map) ef.hom_inv_id
      _ = _ := (H0.shift n').map_id _
  have hCancel : (H0.shift n').map ef.hom ≫ (H0.shift n').map ef.inv ≫
      (diagramConeHomologyIso F hF n').hom.app (mk₁ f) =
      (diagramConeHomologyIso F hF n').hom.app (mk₁ f) :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (fun q => q ≫ (diagramConeHomologyIso F hF n').hom.app (mk₁ f)) hRound).trans
        (Category.id_comp _))
  calc
    _ = ((H0.shift n).map eg.inv ≫ (canonicalDiagramSpectralObject F).δ f g n n' hn ≫
          (H0.shift n').map ef.hom) ≫
          ((H0.shift n').map ef.inv ≫ (diagramConeHomologyIso F hF n').hom.app (mk₁ f)) := by
      simpa only [Category.assoc] using
        congrArg (fun q => (H0.shift n).map eg.inv ≫
          (canonicalDiagramSpectralObject F).δ f g n n' hn ≫ q) hCancel.symm
    _ = H0.homologySequenceδ
        (QF.mapTriangle.obj (CochainComplex.mappingConeCompTriangle (F.map f) (F.map g)))
        n n' hn ≫ uf := congrArg₂ (· ≫ ·) ht hf
    _ = ug ≫ (ofMonicComplexDiagram F hF).δ f g n n' hn := hraw
    _ = _ := congrArg (fun q => q ≫ (ofMonicComplexDiagram F hF).δ f g n n' hn) hg.symm

/-- For a monomorphic diagram of integer cochain complexes in an abelian category,
the quotient spectral object is canonically isomorphic to the homology of Mathlib's
mapping-cone spectral object precomposed with the diagram. The inverse comparison uses
cone-to-cokernel quasi-isomorphisms. Its connecting square has the native sign. -/
def ofMonicComplexDiagramMappingConeIso (F : ι ⥤ CochainComplex C ℤ)
    (hF : ∀ {i j : ι} (f : i ⟶ j), Mono (F.map f)) :
    ofMonicComplexDiagram F hF ≅
      ((HomotopyCategory.spectralObjectMappingCone C).precomp F).mapHomologicalFunctor
        (HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0) where
  inv :=
    { hom n := (diagramConeHomologyIso F hF n).hom
      comm := by
        intro n n' hn i j k f g
        exact diagramConeHomologyIso_delta F hF f g n n' hn }
  hom :=
    { hom n := (diagramConeHomologyIso F hF n).inv
      comm := by
        intro n n' hn i j k f g
        let e₀ := (diagramConeHomologyIso F hF n).app (mk₁ g)
        let e₁ := (diagramConeHomologyIso F hF n').app (mk₁ f)
        have h := diagramConeHomologyIso_delta F hF f g n n' hn
        apply (cancel_mono e₁.hom).mp
        calc
          _ = (ofMonicComplexDiagram F hF).δ f g n n' hn := by
            rw [Category.assoc, e₁.inv_hom_id, Category.comp_id]
          _ = e₀.inv ≫ ((canonicalDiagramSpectralObject F).δ f g n n' hn ≫ e₁.hom) := by
            rw [h]
            exact (e₀.inv_hom_id_assoc _).symm
          _ = _ := (Category.assoc _ _ _).symm }
  hom_inv_id := by
    apply Hom.ext
    funext n
    exact (diagramConeHomologyIso F hF n).inv_hom_id
  inv_hom_id := by
    apply Hom.ext
    funext n
    exact (diagramConeHomologyIso F hF n).hom_inv_id

/-- The inverse comparison is the native homology-factor map followed by homology of
cone-to-cokernel projection on the interval, retaining the actual endpoints. -/
theorem ofMonicComplexDiagramMappingConeIso_inv_hom_app
    (F : ι ⥤ CochainComplex C ℤ)
    (hF : ∀ {i j : ι} (f : i ⟶ j), Mono (F.map f))
    (n : ℤ) (S : ComposableArrows ι 1) :
    ((ofMonicComplexDiagramMappingConeIso F hF).inv.hom n).app S =
      (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n).hom.app
        (CochainComplex.mappingCone (F.map S.hom)) ≫
      HomologicalComplex.homologyMap
        (CochainComplex.mappingCone.descShortComplex
          (ShortComplex.mk (F.map S.hom) (cokernel.π (F.map S.hom))
            (cokernel.condition (F.map S.hom)))) n := rfl

/-- The comparison of canonical cone intervals with quotient intervals commutes with
both connecting maps, with the positive native short-exact boundary convention. -/
theorem ofMonicComplexDiagramMappingConeIso_inv_δ
    (F : ι ⥤ CochainComplex C ℤ)
    (hF : ∀ {i j : ι} (f : i ⟶ j), Mono (F.map f))
    {i j k : ι} (f : i ⟶ j) (g : j ⟶ k)
    (n n' : ℤ) (hn : n + 1 = n') :
    (((HomotopyCategory.spectralObjectMappingCone C).precomp F).mapHomologicalFunctor
      (HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0)).δ f g n n' hn ≫
        ((ofMonicComplexDiagramMappingConeIso F hF).inv.hom n').app (mk₁ f) =
      ((ofMonicComplexDiagramMappingConeIso F hF).inv.hom n).app (mk₁ g) ≫
        (ofMonicComplexDiagram F hF).δ f g n n' hn :=
  (ofMonicComplexDiagramMappingConeIso F hF).inv.comm n n' hn f g

end Diagram

end CategoryTheory.Abelian.SpectralObject
