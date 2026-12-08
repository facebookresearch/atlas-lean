/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.UnboundedScalar.ScalarModelMaps

/-!
# Coefficient naturality and source-family independence on the full derived category

Actual additive coefficient transformations act on the source homotopy models and lift
through native derived localization. Their identity and composition laws, and compatibility
with changing the actual source family, follow from the native transformations and uniquely
characterized source lifts. No desired naturality or model-comparison law is an input.

The source families consist of actual arbitrary-unbounded K-projective/QI replacements.
Their general existence remains a separate prerequisite. The comparison is valid for
nonexact additive coefficient functors because source QIs have already become homotopy
isomorphisms before applying those functors.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory

universe u uD vD

namespace ModuleCat.DerivedTensor.UnboundedScalar

variable {R : Type u} [CommRing R] [HasDerivedCategory (ModuleCat.{u} R)]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory D]
  {F G H : ModuleCat.{u} R ⥤ D} [F.Additive] [G.Additive] [H.Additive]

/-- The actual coefficient transformation on native homotopy values, without any exactness premise. -/
def modelHomotopyCoefficientMap (τ : F ⟶ G) : modelHomotopyValue F ⟶ modelHomotopyValue G :=
  Functor.whiskerRight (τ.mapHomotopyCategory (.up ℤ)) DerivedCategory.Qh

/-- Apply an actual coefficient transformation to every selected source replacement. -/
def sourceModelCoefficientMap (P : SourceModelFamily (R := R)) (τ : F ⟶ G) :
    sourceModelValue F P ⟶ sourceModelValue G P :=
  Functor.whiskerLeft (sourceReplacementFunctor P) (modelHomotopyCoefficientMap τ)

/-- The actual coefficient action respects identity transformations before localization. -/
theorem sourceModelCoefficientMap_id (P : SourceModelFamily (R := R)) :
    sourceModelCoefficientMap P (𝟙 F) = 𝟙 (sourceModelValue F P) := by
  apply NatTrans.ext
  funext X
  change DerivedCategory.Qh.map ((NatTrans.mapHomotopyCategory (𝟙 F) (.up ℤ)).app _) = 𝟙 _
  rw [NatTrans.mapHomotopyCategory_id, NatTrans.id_app, Functor.map_id]

/-- The actual coefficient action respects composition before localization. -/
theorem sourceModelCoefficientMap_comp (P : SourceModelFamily (R := R))
    (τ : F ⟶ G) (σ : G ⟶ H) :
    sourceModelCoefficientMap P (τ ≫ σ) =
      sourceModelCoefficientMap P τ ≫ sourceModelCoefficientMap P σ := by
  apply NatTrans.ext
  funext X
  change DerivedCategory.Qh.map (((τ ≫ σ).mapHomotopyCategory (.up ℤ)).app _) =
    DerivedCategory.Qh.map ((τ.mapHomotopyCategory (.up ℤ)).app _) ≫
      DerivedCategory.Qh.map ((σ.mapHomotopyCategory (.up ℤ)).app _)
  rw [NatTrans.mapHomotopyCategory_comp, NatTrans.comp_app, Functor.map_comp]

/-- Native localization earns the coefficient transformation on the full derived category. -/
def sourceDerivedCoefficientMap (P : SourceModelFamily (R := R)) (τ : F ⟶ G) :
    sourceDerivedFunctor F P ⟶ sourceDerivedFunctor G P :=
  Localization.liftNatTrans DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} R) (.up ℤ))
    (sourceModelValue F P) (sourceModelValue G P) _ _ (sourceModelCoefficientMap P τ)

/-- The derived coefficient action retains the actual source-model component formula. -/
theorem sourceDerivedCoefficientMap_app (P : SourceModelFamily (R := R)) (τ : F ⟶ G)
    (X : CochainComplex (ModuleCat.{u} R) ℤ) :
    (sourceDerivedCoefficientMap P τ).app (DerivedCategory.Q.obj X) =
      (sourceDerivedComputation F P).hom.app X ≫
        (modelHomotopyCoefficientMap τ).app
          ((HomotopyCategory.quotient (ModuleCat.{u} R) (.up ℤ)).obj (P X).complex) ≫
        (sourceDerivedComputation G P).inv.app X :=
  Localization.liftNatTrans_app _ _ _ _ _ _ _ _

/-- Identity coefficient maps remain identities on the full derived category. -/
theorem sourceDerivedCoefficientMap_id (P : SourceModelFamily (R := R)) :
    sourceDerivedCoefficientMap P (𝟙 F) = 𝟙 (sourceDerivedFunctor F P) := by
  unfold sourceDerivedCoefficientMap
  rw [sourceModelCoefficientMap_id, Localization.liftNatTrans_id]

/-- Composed coefficient maps remain composed after full-derived localization. -/
theorem sourceDerivedCoefficientMap_comp (P : SourceModelFamily (R := R))
    (τ : F ⟶ G) (σ : G ⟶ H) :
    sourceDerivedCoefficientMap P τ ≫ sourceDerivedCoefficientMap P σ =
      sourceDerivedCoefficientMap P (τ ≫ σ) := by
  unfold sourceDerivedCoefficientMap
  rw [Localization.comp_liftNatTrans, sourceModelCoefficientMap_comp]

/-- The earned native source-family comparison on actual coefficient model values. -/
def sourceModelFamilyComparisonIso (F : ModuleCat.{u} R ⥤ D) [F.Additive]
    (P Q : SourceModelFamily (R := R)) : sourceModelValue F P ≅ sourceModelValue F Q :=
  Functor.isoWhiskerRight (sourceReplacementComparisonIso P Q) (modelHomotopyValue F)

/-- Native localization transports the earned source-family comparison to the full derived functors. -/
def sourceDerivedFamilyComparisonIso (F : ModuleCat.{u} R ⥤ D) [F.Additive]
    (P Q : SourceModelFamily (R := R)) : sourceDerivedFunctor F P ≅ sourceDerivedFunctor F Q :=
  Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} R) (.up ℤ))
    (sourceModelValue F P) (sourceModelValue F Q) _ _ (sourceModelFamilyComparisonIso F P Q)

/-- Source-family comparison on a representative is its actual uniquely lifted source identity map. -/
theorem sourceDerivedFamilyComparisonIso_app (F : ModuleCat.{u} R ⥤ D) [F.Additive]
    (P Q : SourceModelFamily (R := R)) (X : CochainComplex (ModuleCat.{u} R) ℤ) :
    (sourceDerivedFamilyComparisonIso F P Q).hom.app (DerivedCategory.Q.obj X) =
      (sourceDerivedComputation F P).hom.app X ≫
        (modelHomotopyValue F).map ((P X).derivedLift (Q X) (𝟙 _)) ≫
        (sourceDerivedComputation F Q).inv.app X :=
  Localization.liftNatTrans_app _ _ _ _ _ _ _ _

/-- Derived family comparisons are transitive because their actual source identity lifts compose. -/
theorem sourceDerivedFamilyComparisonIso_comp (F : ModuleCat.{u} R ⥤ D) [F.Additive]
    (P Q T : SourceModelFamily (R := R)) :
    sourceDerivedFamilyComparisonIso F P Q ≪≫ sourceDerivedFamilyComparisonIso F Q T =
      sourceDerivedFamilyComparisonIso F P T := by
  apply Iso.ext
  apply Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} R) (.up ℤ))
  intro X
  simp only [Iso.trans_hom, NatTrans.comp_app, sourceDerivedFamilyComparisonIso_app,
    Category.assoc, Iso.inv_hom_id_app_assoc, ← Functor.map_comp,
    ← SourceModel.derivedLift_comp, Category.id_comp]

/-- Coefficient transformations commute with changing the actual arbitrary-unbounded source family. -/
theorem sourceDerivedCoefficientMap_family_naturality
    (P Q : SourceModelFamily (R := R)) (τ : F ⟶ G) :
    (sourceDerivedFamilyComparisonIso F P Q).hom ≫ sourceDerivedCoefficientMap Q τ =
      sourceDerivedCoefficientMap P τ ≫ (sourceDerivedFamilyComparisonIso G P Q).hom := by
  apply Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} R) (.up ℤ))
  intro X
  simp only [NatTrans.comp_app, sourceDerivedFamilyComparisonIso_app,
    sourceDerivedCoefficientMap_app, Category.assoc, Iso.inv_hom_id_app_assoc]
  simpa only [Category.assoc] using congrArg
    (fun k => (sourceDerivedComputation F P).hom.app X ≫ k ≫
      (sourceDerivedComputation G Q).inv.app X)
    ((modelHomotopyCoefficientMap τ).naturality ((P X).derivedLift (Q X) (𝟙 _)))

end ModuleCat.DerivedTensor.UnboundedScalar
