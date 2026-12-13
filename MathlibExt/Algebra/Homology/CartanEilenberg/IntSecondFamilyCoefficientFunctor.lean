/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntSecondFamilyDerivedCoefficientNaturality
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# The ordinary CE second page as a coefficient functor

Additive coefficient functors whose given CE bicomplex has a total form a
native full subcategory. The actual second-page maps are functorial there
and the original ordinary derived comparison is a natural isomorphism.
Coefficient transformations also commute with the actual total and tail
maps induced by bicomplex lifts.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

universe uC vC uD vD

namespace HomologicalComplex₂.ResolutionProductTailCoefficient

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {K L : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)}
  {F G : C ⥤ D} [F.Additive] [G.Additive]

private theorem mapped_naturality (α : F ⟶ G) (v : K ⟶ L) :
    ((G.op.mapHomologicalComplex (.down ℤ)).mapHomologicalComplex (.down ℤ)).map v ≫
        bicomplexMap L α =
      bicomplexMap K α ≫
        ((F.op.mapHomologicalComplex (.down ℤ)).mapHomologicalComplex (.down ℤ)).map v :=
  ((NatTrans.mapHomologicalComplex (NatTrans.mapHomologicalComplex
    (NatTrans.op α) (.down ℤ)) (.down ℤ)).naturality v)

local notation "KF" => F.op.mapBicomplexInt K
local notation "KG" => G.op.mapBicomplexInt K
local notation "LF" => F.op.mapBicomplexInt L
local notation "LG" => G.op.mapBicomplexInt L

variable [KF.HasTotal (.down ℤ)] [KG.HasTotal (.down ℤ)]
  [LF.HasTotal (.down ℤ)] [LG.HasTotal (.down ℤ)]

/-- Coefficient transformations commute with the actual total map of a bicomplex lift. -/
@[reassoc]
theorem totalMap_naturality (α : F ⟶ G) (v : K ⟶ L) :
    totalMap L α ≫ oppositeTotalMap (G.op.mapBicomplexIntFunctor.map v) =
      oppositeTotalMap (F.op.mapBicomplexIntFunctor.map v) ≫ totalMap K α := by
  simpa only [oppositeTotalMap_comp, totalMap] using
    congrArg (fun f => oppositeTotalMap f) (mapped_naturality α v)

/-- The same coefficient square retains every original tail cutoff. -/
@[reassoc]
theorem tailMap_naturality (α : F ⟶ G) (v : K ⟶ L) (p : ℤ) :
    tailMap L α p ≫ dualResolutionTailHom (G.op.mapBicomplexIntFunctor.map v) p =
      dualResolutionTailHom (F.op.mapBicomplexIntFunctor.map v) p ≫ tailMap K α p := by
  simpa only [dualResolutionTailHom_comp, tailMap] using
    congrArg (fun f => dualResolutionTailHom f p) (mapped_naturality α v)

end HomologicalComplex₂.ResolutionProductTailCoefficient

namespace CategoryTheory

variable (C : Type uC) [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  (D : Type uD) [Category.{vD} D] [Abelian D]

/-- Ordinary right derivation is functorial in the bundled additive coefficient functor. -/
def rightDerivedDegreeFunctor (n : ℕ) : (C ⥤+ D) ⥤ (C ⥤ D) where
  obj F := F.obj.rightDerived n
  map α := NatTrans.rightDerived α.hom n
  map_id F := by
    simpa only [ObjectProperty.FullSubcategory.id_hom] using NatTrans.rightDerived_id F.obj n
  map_comp α β := by
    simpa only [ObjectProperty.FullSubcategory.comp_hom] using
      NatTrans.rightDerived_comp α.hom β.hom n

@[simp]
theorem rightDerivedDegreeFunctor_map (n : ℕ) {F G : C ⥤+ D} (α : F ⟶ G) :
    (rightDerivedDegreeFunctor C D n).map α = NatTrans.rightDerived α.hom n := rfl

end CategoryTheory

namespace CochainComplex.InjectiveCartanEilenbergResolutionInt

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {A : CochainComplex C ℤ} (Q : InjectiveCartanEilenbergResolutionInt A)

/-- The structural coefficient domain requires only a total of the actual mapped bicomplex. -/
def coefficientModels : ObjectProperty (C ⥤+ D) :=
  fun F => (F.obj.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)

private instance coefficientModel_hasTotal (F : (coefficientModels Q (D := D)).FullSubcategory) :
    (F.obj.obj.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ) := F.property

private theorem bicomplexMap_id (F : C ⥤ D) [F.Additive] :
    ResolutionProductTailCoefficient.bicomplexMap Q.bicomplex (𝟙 F) =
      𝟙 (F.op.mapBicomplexInt Q.bicomplex) := by
  simp only [ResolutionProductTailCoefficient.bicomplexMap, NatTrans.op_id,
    NatTrans.mapHomologicalComplex_id, NatTrans.id_app]

private theorem bicomplexMap_comp {F G H : C ⥤ D} [F.Additive] [G.Additive] [H.Additive]
    (α : F ⟶ G) (β : G ⟶ H) :
    ResolutionProductTailCoefficient.bicomplexMap Q.bicomplex (α ≫ β) =
      ResolutionProductTailCoefficient.bicomplexMap Q.bicomplex β ≫
        ResolutionProductTailCoefficient.bicomplexMap Q.bicomplex α := by
  simp only [ResolutionProductTailCoefficient.bicomplexMap, NatTrans.op_comp,
    NatTrans.mapHomologicalComplex_comp, NatTrans.comp_app]

private theorem diagramMap_id (F : C ⥤ D) [F.Additive]
    [(F.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)] :
    ResolutionProductTailCoefficient.diagramMap Q.bicomplex (𝟙 F) =
      𝟙 (F.op.mapBicomplexInt Q.bicomplex).dualResolutionTailEIntFunctor := by
  apply NatTrans.ext
  funext i
  induction i using WithBotTop.rec
  all_goals simp only [ResolutionProductTailCoefficient.diagramMap, NatTrans.id_app,
    ResolutionProductTailCoefficient.tailMap, ResolutionProductTailCoefficient.totalMap,
    bicomplexMap_id, dualResolutionTailHom_id, oppositeTotalMap_id]

private theorem diagramMap_comp {F G H : C ⥤ D} [F.Additive] [G.Additive] [H.Additive]
    [(F.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)]
    [(G.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)]
    [(H.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)]
    (α : F ⟶ G) (β : G ⟶ H) :
    ResolutionProductTailCoefficient.diagramMap Q.bicomplex (α ≫ β) =
      ResolutionProductTailCoefficient.diagramMap Q.bicomplex α ≫
        ResolutionProductTailCoefficient.diagramMap Q.bicomplex β := by
  apply NatTrans.ext
  funext i
  induction i using WithBotTop.rec
  all_goals simp only [ResolutionProductTailCoefficient.diagramMap, NatTrans.comp_app,
    ResolutionProductTailCoefficient.tailMap, ResolutionProductTailCoefficient.totalMap,
    bicomplexMap_comp, dualResolutionTailHom_comp, oppositeTotalMap_comp, Category.id_comp]

/-- The actual native coefficient maps form a functor of whole spectral sequences. -/
@[simps obj map]
def coefficientSpectralSequenceFunctor : (coefficientModels Q (D := D)).FullSubcategory ⥤
    CategoryTheory.SpectralSequence D
      (fun r => ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)) 1 where
  obj F := (F.obj.obj.op.mapBicomplexInt Q.bicomplex).dualResolutionTailSpectralSequence
  map α := ResolutionProductTailCoefficient.spectralSequenceMap Q.bicomplex α.hom.hom
  map_id F := by
    simp only [ObjectProperty.FullSubcategory.id_hom,
      ResolutionProductTailCoefficient.spectralSequenceMap,
      ResolutionProductTailCoefficient.spectralObjectMap, diagramMap_id Q F.obj.obj,
      CategoryTheory.Abelian.SpectralObject.ofMonicComplexDiagramMap_id,
      CategoryTheory.Abelian.SpectralObject.Hom.spectralSequenceMap_id]
  map_comp α β := by
    simp only [ObjectProperty.FullSubcategory.comp_hom,
      ResolutionProductTailCoefficient.spectralSequenceMap,
      ResolutionProductTailCoefficient.spectralObjectMap, diagramMap_comp Q α.hom.hom β.hom.hom,
      CategoryTheory.Abelian.SpectralObject.ofMonicComplexDiagramMap_comp,
      CategoryTheory.Abelian.SpectralObject.Hom.spectralSequenceMap_comp]

/-- The native second-page coefficient maps form a genuine functor on the structural domain. -/
def secondPageCoefficientFunctor (p : ℕ) (q : ℤ) :
    (coefficientModels Q (D := D)).FullSubcategory ⥤ D :=
  Q.coefficientSpectralSequenceFunctor ⋙ CategoryTheory.SpectralSequence.pageFunctor D
    (fun r => ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)) 1 2 (by omega) ⋙
      HomologicalComplex.eval D (ComplexShape.up' ((2, 1 - 2) : ℤ × ℤ)) ((p : ℤ), q)

variable [HasInjectiveResolutions C]

/-- The ordinary derived coefficient functor uses the canonical native maps and original cohomology. -/
def ordinaryCoefficientFunctor (p : ℕ) (q : ℤ) :
    (coefficientModels Q (D := D)).FullSubcategory ⥤ D :=
  (coefficientModels Q (D := D)).ι ⋙ CategoryTheory.rightDerivedDegreeFunctor C D p ⋙
    (evaluation C D).obj (A.homology q)

/-- The original ordinary CE second-page chart is a natural isomorphism of coefficient functors. -/
def secondPageCoefficientNatIso (p : ℕ) (q : ℤ) :
    Q.secondPageCoefficientFunctor p q ≅ Q.ordinaryCoefficientFunctor p q :=
  NatIso.ofComponents (fun F => Q.secondFamilyPageTwoDerivedIso F.obj.obj p q)
    (fun α => secondFamilyPageTwoDerivedIso_naturality Q α.hom.hom p q)

@[simp]
theorem secondPageCoefficientNatIso_hom_app (p : ℕ) (q : ℤ)
    (F : (coefficientModels Q (D := D)).FullSubcategory) :
    (Q.secondPageCoefficientNatIso p q).hom.app F =
      (Q.secondFamilyPageTwoDerivedIso F.obj.obj p q).hom := rfl

end CochainComplex.InjectiveCartanEilenbergResolutionInt
