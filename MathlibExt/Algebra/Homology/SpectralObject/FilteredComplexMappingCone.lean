/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralObject.FilteredComplex
public import MathlibExt.Algebra.Homology.MappingConeCokernelConnecting
public import MathlibExt.Algebra.Homology.ShortComplex.ShortExactSequences
public import Mathlib.Algebra.Homology.QuasiIso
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

/-- The native cone-to-cokernel projection is natural in every arrow of a cochain diagram.
No monicity is needed for this natural transformation. -/
def intervalMappingConeDesc (F : ι ⥤ CochainComplex C ℤ) :
    (F.mapComposableArrows 1 ⋙ HomotopyCategory.composableArrowsFunctor C) ⟶
      intervalQuotientFunctor F where
  app S := CochainComplex.mappingCone.descShortComplex
    (ShortComplex.cokernelSequence (F.map S.hom))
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

/-- For a monomorphic diagram, the native cone projection gives the natural isomorphism
from the canonical cone-interval homology to quotient-interval homology in degree n. -/
def intervalMappingConeHomologyIso (F : ι ⥤ CochainComplex C ℤ)
    (hF : ∀ {i j : ι} (f : i ⟶ j), Mono (F.map f)) (n : ℤ) :
    ((((HomotopyCategory.spectralObjectMappingCone C).precomp F).mapHomologicalFunctor
      (HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0)).H n) ≅
      (ofMonicComplexDiagram F hF).H n := by
  let Hn := HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n
  let e : (F.mapComposableArrows 1 ⋙ HomotopyCategory.composableArrowsFunctor C) ⋙ Hn ≅
      intervalQuotientFunctor F ⋙ Hn :=
    NatIso.ofComponents (fun S => by
      letI instMonoInterval : Mono (F.map S.hom) := hF S.hom
      letI instQuasiIsoDesc : _root_.QuasiIso ((intervalMappingConeDesc F).app S) :=
        CochainComplex.mappingCone.quasiIso_descShortComplex
          (ShortComplex.shortExact_cokernelSequence (F.map S.hom))
      letI instIsoHomologyDesc : IsIso (Hn.map ((intervalMappingConeDesc F).app S)) := by
        change IsIso (HomologicalComplex.homologyMap ((intervalMappingConeDesc F).app S) n)
        exact (_root_.quasiIsoAt_iff_isIso_homologyMap _ n).mp inferInstance
      exact asIso (Hn.map ((intervalMappingConeDesc F).app S))) (by
        intro S T φ
        change Hn.map ((F.mapComposableArrows 1 ⋙
          HomotopyCategory.composableArrowsFunctor C).map φ) ≫
            Hn.map ((intervalMappingConeDesc F).app T) =
          Hn.map ((intervalMappingConeDesc F).app S) ≫
            Hn.map ((intervalQuotientFunctor F).map φ)
        exact (Hn.map_comp _ _).symm.trans
          ((congrArg Hn.map ((intervalMappingConeDesc F).naturality φ)).trans
            (Hn.map_comp _ _)))
  exact Functor.isoWhiskerLeft
    (F.mapComposableArrows 1 ⋙ HomotopyCategory.composableArrowsFunctor C)
    (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n) ≪≫ e

private theorem intervalMappingConeHomologyIso_hom_app
    (F : ι ⥤ CochainComplex C ℤ)
    (hF : ∀ {i j : ι} (f : i ⟶ j), Mono (F.map f))
    (n : ℤ) (T : ComposableArrows ι 1) :
    (intervalMappingConeHomologyIso F hF n).hom.app T =
      (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n).hom.app
          ((diagramConeFunctor F).obj T) ≫
        HomologicalComplex.homologyMap ((intervalMappingConeDesc F).app T) n := rfl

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
  let eg := S.ω₁.mapIso (F.mapComposableArrowsObjMk₁Iso g)
  let ef := S.ω₁.mapIso (F.mapComposableArrowsObjMk₁Iso f)
  let b : S.ω₁.obj (mk₁ (F.map g)) ⟶ (S.ω₁.obj (mk₁ (F.map f)))⟦(1 : ℤ)⟧ :=
    S.δ'.app ((F.mapComposableArrows 2).obj (mk₂ f g))
  have hDegree : (1 : ℤ) + n = n' := by simpa only [add_comm] using hn
  have hδ : (S.precomp F).δ f g = eg.hom ≫ b ≫ ef.inv⟦(1 : ℤ)⟧' := rfl
  have hmid : b =
      ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).mapTriangle.obj
        (CochainComplex.mappingConeCompTriangle (F.map f) (F.map g))).mor₃ := by
    dsimp only [b, S, HomotopyCategory.spectralObjectMappingCone, Functor.mapComposableArrows,
      ComposableArrows.mk₂, ComposableArrows.map', ComposableArrows.Precomp.map]
    rfl
  change (H0.shift n).map eg.inv ≫
      ((S.precomp F).mapHomologicalFunctor H0).δ f g n n' hn ≫
        (H0.shift n').map ef.hom = _
  rw [Triangulated.SpectralObject.mapHomologicalFunctor_δ
    (X := S.precomp F) (F := H0) f g n n' hn]
  change (H0.shift n).map eg.inv ≫ H0.shiftMap ((S.precomp F).δ f g) n n' hDegree ≫
    (H0.shift n').map ef.hom = H0.homologySequenceδ
      ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).mapTriangle.obj
        (CochainComplex.mappingConeCompTriangle (F.map f) (F.map g))) n n' hn
  have hs : H0.shiftMap ((S.precomp F).δ f g) n n' hDegree =
      (H0.shift n).map eg.hom ≫
        (H0.shiftMap b n n' hDegree ≫ (H0.shift n').map ef.inv) := by
    calc
      _ = H0.shiftMap (eg.hom ≫ b ≫ ef.inv⟦(1 : ℤ)⟧') n n' hDegree :=
        congrArg (fun t => H0.shiftMap t n n' hDegree) hδ
      _ = (H0.shift n).map eg.hom ≫
          H0.shiftMap (b ≫ ef.inv⟦(1 : ℤ)⟧') n n' hDegree :=
        H0.shiftMap_comp' eg.hom (b ≫ ef.inv⟦(1 : ℤ)⟧') n n' hDegree
      _ = _ := congrArg (fun t => (H0.shift n).map eg.hom ≫ t)
        (H0.shiftMap_comp b ef.inv n n' hDegree)
  have hb : H0.shiftMap b n n' hDegree = H0.homologySequenceδ
      ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).mapTriangle.obj
        (CochainComplex.mappingConeCompTriangle (F.map f) (F.map g))) n n' hn := by
    change H0.shiftMap b n n' hDegree = H0.shiftMap
      ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).mapTriangle.obj
        (CochainComplex.mappingConeCompTriangle (F.map f) (F.map g))).mor₃ n n' hDegree
    exact congrArg (fun t => H0.shiftMap t n n' hDegree) hmid
  rw [hs]
  let a := (H0.shift n).map eg.inv
  let a' := (H0.shift n).map eg.hom
  let c := H0.shiftMap b n n' hDegree
  let d := (H0.shift n').map ef.inv
  let d' := (H0.shift n').map ef.hom
  have ha : a ≫ a' = 𝟙 _ :=
    ((H0.shift n).map_comp eg.inv eg.hom).symm.trans
      ((congrArg ((H0.shift n).map) eg.inv_hom_id).trans ((H0.shift n).map_id _))
  have hd : d ≫ d' = 𝟙 _ :=
    ((H0.shift n').map_comp ef.inv ef.hom).symm.trans
      ((congrArg ((H0.shift n').map) ef.inv_hom_id).trans ((H0.shift n').map_id _))
  have hAssoc : a ≫ ((a' ≫ c ≫ d) ≫ d') = (a ≫ a') ≫ c ≫ (d ≫ d') :=
    (congrArg (fun t => a ≫ t) (Category.assoc a' (c ≫ d) d')).trans
      ((congrArg (fun t => a ≫ a' ≫ t) (Category.assoc c d d')).trans
        (Category.assoc a a' (c ≫ (d ≫ d'))).symm)
  have hCancel : (a ≫ a') ≫ c ≫ (d ≫ d') = c :=
    (congrArg (fun t => t ≫ c ≫ (d ≫ d')) ha).trans
      ((Category.id_comp _).trans
        ((congrArg (fun t => c ≫ t) hd).trans (Category.comp_id _)))
  exact hAssoc.trans (hCancel.trans hb)

private theorem intervalMappingConeDesc_transport (F : ι ⥤ CochainComplex C ℤ)
    {i j : ι} (f : i ⟶ j) :
    (mappedIntervalConeIso F f).inv ≫ (intervalMappingConeDesc F).app (mk₁ f) =
      coneCokernelDesc (F.map f) := by
  let γ := F.mapComposableArrowsObjMk₁Iso f
  have h := (intervalMappingConeDesc (𝟭 (CochainComplex C ℤ))).naturality γ.hom
  have hq : (intervalQuotientFunctor (𝟭 (CochainComplex C ℤ))).map γ.hom =
      𝟙 (cokernel (F.map f)) := by
    apply (cancel_epi (cokernel.π (F.map f))).mp
    have hπ := intervalQuotientFunctor_π_map (𝟭 (CochainComplex C ℤ)) γ.hom
    change cokernel.π (F.map f) ≫
      (intervalQuotientFunctor (𝟭 (CochainComplex C ℤ))).map γ.hom =
        γ.hom.app 1 ≫ cokernel.π (F.map f) at hπ
    have hi : γ.hom.app 1 = 𝟙 (F.obj j) := rfl
    exact hπ.trans ((congrArg (fun q => q ≫ cokernel.π (F.map f)) hi).trans
      ((Category.id_comp _).trans ((Category.comp_id _).symm)))
  have hc : (mappedIntervalConeIso F f).hom ≫ coneCokernelDesc (F.map f) =
      (intervalMappingConeDesc F).app (mk₁ f) := by
    rw [hq] at h
    have hId : (intervalMappingConeDesc (𝟭 (CochainComplex C ℤ))).app
        ((F.mapComposableArrows 1).obj (mk₁ f)) ≫ 𝟙 (cokernel (F.map f)) =
      (intervalMappingConeDesc (𝟭 (CochainComplex C ℤ))).app
        ((F.mapComposableArrows 1).obj (mk₁ f)) := Category.comp_id _
    have hReduced := h.trans hId
    change (mappedIntervalConeIso F f).hom ≫ coneCokernelDesc (F.map f) =
      (intervalMappingConeDesc F).app (mk₁ f) at hReduced
    exact hReduced
  exact (congrArg (fun q => (mappedIntervalConeIso F f).inv ≫ q) hc.symm).trans
    ((mappedIntervalConeIso F f).inv_hom_id_assoc (coneCokernelDesc (F.map f)))

private theorem intervalMappingConeHomologyIso_transport (F : ι ⥤ CochainComplex C ℤ)
    (hF : ∀ {i j : ι} (f : i ⟶ j), Mono (F.map f))
    {i j : ι} (f : i ⟶ j) (n : ℤ) :
    ((HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0).shift n).map
        ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map (mappedIntervalConeIso F f).inv) ≫
        (intervalMappingConeHomologyIso F hF n).hom.app (mk₁ f) =
      (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n).hom.app
          (CochainComplex.mappingCone (F.map f)) ≫
        HomologicalComplex.homologyMap (coneCokernelDesc (F.map f)) n := by
  let e := mappedIntervalConeIso F f
  let Hn := HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n
  let a := (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n).hom
  have hNat : ((HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0).shift n).map
      ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map e.inv) ≫
        a.app ((diagramConeFunctor F).obj (mk₁ f)) =
      a.app (CochainComplex.mappingCone (F.map f)) ≫ Hn.map e.inv :=
    a.naturality e.inv
  rw [intervalMappingConeHomologyIso_hom_app]
  have hComp : Hn.map e.inv ≫ HomologicalComplex.homologyMap
      ((intervalMappingConeDesc F).app (mk₁ f)) n =
    HomologicalComplex.homologyMap (e.inv ≫ (intervalMappingConeDesc F).app (mk₁ f)) n :=
    (HomologicalComplex.homologyMap_comp e.inv ((intervalMappingConeDesc F).app (mk₁ f)) n).symm
  let u := ((HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0).shift n).map
    ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map e.inv)
  let v := a.app ((diagramConeFunctor F).obj (mk₁ f))
  let w := HomologicalComplex.homologyMap ((intervalMappingConeDesc F).app (mk₁ f)) n
  let z := a.app (CochainComplex.mappingCone (F.map f))
  let r := Hn.map e.inv
  change u ≫ v ≫ w = z ≫ HomologicalComplex.homologyMap (coneCokernelDesc (F.map f)) n
  exact (Category.assoc u v w).symm.trans
    ((congrArg (fun t => t ≫ w) hNat).trans
      ((Category.assoc z r w).trans
        ((congrArg (fun t => z ≫ t) hComp).trans
          (congrArg (fun t => z ≫ HomologicalComplex.homologyMap t n)
            (intervalMappingConeDesc_transport F f)))))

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
  exact (CochainComplex.mappingCone.homologySequenceδ_cokernelComp f g n n' hn).trans
    (Category.assoc
      ((HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) n).hom.app
        (CochainComplex.mappingCone g))
      (HomologicalComplex.homologyMap (coneCokernelDesc g) n)
      ((CategoryTheory.cokernelCompShortComplex_shortExact f g).δ n n' hn)).symm

private theorem intervalMappingConeHomologyIso_delta (F : ι ⥤ CochainComplex C ℤ)
    (hF : ∀ {i j : ι} (f : i ⟶ j), Mono (F.map f))
    {i j k : ι} (f : i ⟶ j) (g : j ⟶ k) (n n' : ℤ) (hn : n + 1 = n') :
    (canonicalDiagramSpectralObject F).δ f g n n' hn ≫
        (intervalMappingConeHomologyIso F hF n').hom.app (mk₁ f) =
      (intervalMappingConeHomologyIso F hF n).hom.app (mk₁ g) ≫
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
      (intervalMappingConeHomologyIso F hF n').hom.app (mk₁ f) = uf :=
    intervalMappingConeHomologyIso_transport F hF f n'
  have hg : (H0.shift n).map eg.inv ≫
      (intervalMappingConeHomologyIso F hF n).hom.app (mk₁ g) = ug :=
    intervalMappingConeHomologyIso_transport F hF g n
  let instMonoMappedSecond : Mono (F.map g) := hF g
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
      (intervalMappingConeHomologyIso F hF n').hom.app (mk₁ f) =
      (intervalMappingConeHomologyIso F hF n').hom.app (mk₁ f) :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (fun q => q ≫ (intervalMappingConeHomologyIso F hF n').hom.app (mk₁ f))
        hRound).trans
        (Category.id_comp _))
  have hLeft : (H0.shift n).map eg.inv ≫
      (canonicalDiagramSpectralObject F).δ f g n n' hn ≫
        (intervalMappingConeHomologyIso F hF n').hom.app (mk₁ f) =
    ((H0.shift n).map eg.inv ≫ (canonicalDiagramSpectralObject F).δ f g n n' hn ≫
        (H0.shift n').map ef.hom) ≫
      ((H0.shift n').map ef.inv ≫
        (intervalMappingConeHomologyIso F hF n').hom.app (mk₁ f)) := by
    let a := (H0.shift n).map eg.inv
    let b := (canonicalDiagramSpectralObject F).δ f g n n' hn
    let c := (H0.shift n').map ef.hom
    let d := (H0.shift n').map ef.inv
    let e := (intervalMappingConeHomologyIso F hF n').hom.app (mk₁ f)
    have hAssoc : (a ≫ b ≫ c) ≫ (d ≫ e) = a ≫ b ≫ c ≫ d ≫ e :=
      (Category.assoc a (b ≫ c) (d ≫ e)).trans
        (congrArg (fun t => a ≫ t) (Category.assoc b c (d ≫ e)))
    exact (congrArg (fun t => a ≫ b ≫ t) hCancel.symm).trans hAssoc.symm
  have hMiddle : ((H0.shift n).map eg.inv ≫
      (canonicalDiagramSpectralObject F).δ f g n n' hn ≫ (H0.shift n').map ef.hom) ≫
        ((H0.shift n').map ef.inv ≫
          (intervalMappingConeHomologyIso F hF n').hom.app (mk₁ f)) =
    H0.homologySequenceδ
      (QF.mapTriangle.obj (CochainComplex.mappingConeCompTriangle (F.map f) (F.map g)))
      n n' hn ≫ uf :=
    (congrArg (fun q => q ≫ ((H0.shift n').map ef.inv ≫
        (intervalMappingConeHomologyIso F hF n').hom.app (mk₁ f))) ht).trans
      (congrArg (fun q => H0.homologySequenceδ
        (QF.mapTriangle.obj (CochainComplex.mappingConeCompTriangle (F.map f) (F.map g)))
        n n' hn ≫ q) hf)
  have hRight : ug ≫ (ofMonicComplexDiagram F hF).δ f g n n' hn =
    (H0.shift n).map eg.inv ≫
      (intervalMappingConeHomologyIso F hF n).hom.app (mk₁ g) ≫
        (ofMonicComplexDiagram F hF).δ f g n n' hn :=
    (congrArg (fun q => q ≫ (ofMonicComplexDiagram F hF).δ f g n n' hn) hg.symm).trans
      (Category.assoc _ _ _)
  exact hLeft.trans (hMiddle.trans (hraw.trans hRight))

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
    { hom n := (intervalMappingConeHomologyIso F hF n).hom
      comm := by
        intro n n' hn i j k f g
        exact intervalMappingConeHomologyIso_delta F hF f g n n' hn }
  hom :=
    { hom n := (intervalMappingConeHomologyIso F hF n).inv
      comm := by
        intro n n' hn i j k f g
        let e₀ := (intervalMappingConeHomologyIso F hF n).app (mk₁ g)
        let e₁ := (intervalMappingConeHomologyIso F hF n').app (mk₁ f)
        have h : (canonicalDiagramSpectralObject F).δ f g n n' hn ≫ e₁.hom =
            e₀.hom ≫ (ofMonicComplexDiagram F hF).δ f g n n' hn :=
          intervalMappingConeHomologyIso_delta F hF f g n n' hn
        apply (cancel_mono e₁.hom).mp
        calc
          _ = (ofMonicComplexDiagram F hF).δ f g n n' hn := by
            change ((ofMonicComplexDiagram F hF).δ f g n n' hn ≫ e₁.inv) ≫ e₁.hom = _
            exact (Category.assoc _ _ _).trans
              ((congrArg (fun q => (ofMonicComplexDiagram F hF).δ f g n n' hn ≫ q)
                e₁.inv_hom_id).trans (Category.comp_id _))
          _ = e₀.inv ≫ ((canonicalDiagramSpectralObject F).δ f g n n' hn ≫ e₁.hom) := by
            have h' := congrArg (fun q => e₀.inv ≫ q) h
            exact (h'.trans (e₀.inv_hom_id_assoc _)).symm
          _ = _ := (Category.assoc _ _ _).symm }
  hom_inv_id := by
    apply Hom.ext
    funext n
    exact (intervalMappingConeHomologyIso F hF n).inv_hom_id
  inv_hom_id := by
    apply Hom.ext
    funext n
    exact (intervalMappingConeHomologyIso F hF n).hom_inv_id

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
