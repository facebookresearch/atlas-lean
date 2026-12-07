/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntProductTotalCanonicalComparison
public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleBoundedCanonicalDerivedSections
public import Mathlib.CategoryTheory.Sites.Limits

/-!
# The actual small étale Cartan–Eilenberg model and canonical derived sections

For arbitrary abelian small étale sheaves, the original termwise bounded-below
CE product total computes the native bounded right-derived sections and the
existing canonical total `RΓ`. The global-sections functor is already the
right adjoint of the constant-sheaf functor, which earns its product-fiber
preservation. The chosen CE total earns its support and K-injectivity from
the actual strict support of the original complex and its stored CE fields.

The comparison retains the original CE augmentation, the actual native
bounded injective model, and the original induced maps of certified CE
lifts. Scheme, coefficient and derived-localization universes are independent.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u w vR vAb

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂
open CochainComplex.InjectiveCartanEilenbergResolutionInt

namespace AlgebraicGeometry.Scheme.DerivedSections

variable (X : Scheme.{u})

local notation "Ab" => AddCommGrpCat.{max u w}
local notation "Sh" => Sheaf X.smallEtaleTopology Ab
local notation "Γ" => Sheaf.Γ X.smallEtaleTopology Ab
local notation "Γc" => Γ.mapHomologicalComplex (.up ℤ)
local notation "qSh" => HomotopyCategory.quotient Sh (.up ℤ)
local notation "qAb" => HomotopyCategory.quotient Ab (.up ℤ)
local notation "QhSh" => (DerivedCategory.Qh : HomotopyCategory Sh (.up ℤ) ⥤ DerivedCategory Sh)
local notation "QhAb" => (DerivedCategory.Qh : HomotopyCategory Ab (.up ℤ) ⥤ DerivedCategory Ab)
local notation "RΓ" => HomotopyCategory.KInjectiveResolution.totalRightDerived Sh
  (Γ.mapHomotopyCategory (.up ℤ) ⋙ QhAb)

private instance sheaf_op_total_fibers (n : ℤ) :
    HasColimitsOfShape (Discrete (TotalFiber (.down ℤ) (.down ℤ) (.down ℤ) n)) Shᵒᵖ :=
  inferInstance

private instance abelian_op_total_fibers (n : ℤ) :
    HasColimitsOfShape (Discrete (TotalFiber (.down ℤ) (.down ℤ) (.down ℤ) n)) Abᵒᵖ :=
  inferInstance

/-- The existing global-sections right adjunction earns the indicated
product-fiber preservation. -/
private instance gamma_op_preserves_total_fibers (n : ℤ) :
    PreservesColimitsOfShape
      (Discrete (TotalFiber (.down ℤ) (.down ℤ) (.down ℤ) n)) Γ.op :=
  preservesColimitsOfShape_op
    (Discrete (TotalFiber (.down ℤ) (.down ℤ) (.down ℤ) n)) Γ

variable [HasDerivedCategory.{vR} Sh] [HasDerivedCategory.{vAb} Ab]
  {K L : CochainComplex Sh ℤ}

/-- The actual CE total maps to the native bounded injective model of the original complex. -/
abbrev smallEtaleCEToNativeBounded
    (Q : CochainComplex.InjectiveCartanEilenbergResolutionInt K)
    [Q.bicomplex.HasTotal (.down ℤ)] (b : ℤ) [K.IsStrictlyGE b] :
    Q.productTotalComplex ⟶ smallEtaleNativeBoundedInjectiveModel.{u, w} X K b :=
  productTotalToNativeBounded Q b

/-- The comparison starts with the literal original mapped CE product total. -/
abbrev smallEtaleMappedCETotalToNativeBounded
    (Q : CochainComplex.InjectiveCartanEilenbergResolutionInt K)
    [Q.bicomplex.HasTotal (.down ℤ)]
    [(Γ.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)]
    (b : ℤ) [K.IsStrictlyGE b] :
    Γ.rightMappedTotalInt K Q ⟶
      Γc.obj (smallEtaleNativeBoundedInjectiveModel.{u, w} X K b) :=
  mappedProductTotalToNativeBounded Γ Q b

/-- The actual CE coefficient augmentation and native bounded augmentation
agree through the constructed comparison up to homotopy. -/
abbrev smallEtaleMappedCETotalToNativeBounded_unitHomotopy
    (Q : CochainComplex.InjectiveCartanEilenbergResolutionInt K)
    [Q.bicomplex.HasTotal (.down ℤ)]
    [(Γ.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)]
    (b : ℤ) [K.IsStrictlyGE b] :
    Homotopy (Q.mappedProductTotalAugmentation Γ ≫
      smallEtaleMappedCETotalToNativeBounded.{u, w} X Q b)
      (Γc.map (smallEtaleNativeBoundedInjectiveModelUnit.{u, w} X K b)) :=
  mappedProductTotalToNativeBounded_unitHomotopy Γ Q b

/-- The original section-5.7 hyper-derived value is the native bounded
derived-sections value in the same integer degree. -/
abbrev smallEtaleCEFirstBoundedCohomologyIso
    (Q : CochainComplex.InjectiveCartanEilenbergResolutionInt K)
    [Q.bicomplex.HasTotal (.down ℤ)]
    [(Γ.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)]
    (b : ℤ) [K.IsStrictlyGE b] (n : ℤ) :
    Γ.rightHyperDerivedOfInt K Q n ≅
      (DerivedCategory.Plus.homologyFunctor Ab n).obj
        (Γ.rightDerivedFunctorPlus.obj (Functor.boundedComplexDerivedPlus K b)) :=
  rightHyperDerivedBoundedComparisonIso Γ Q b n

/-- The original hyper-derived augmentation is the actual native bounded
sections unit, as an equality of the original morphisms. -/
@[reassoc]
theorem smallEtaleCEFirstBoundedCohomologyIso_unit
    (Q : CochainComplex.InjectiveCartanEilenbergResolutionInt K)
    [Q.bicomplex.HasTotal (.down ℤ)]
    [(Γ.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)]
    (b : ℤ) [K.IsStrictlyGE b] (n : ℤ) :
    rightHyperDerivedAugmentationMapInt Γ Q n ≫
        (smallEtaleCEFirstBoundedCohomologyIso.{u, w} X Q b n).hom =
      smallEtaleBoundedComplexCohomologyUnit.{u, w} X K b n :=
  rightHyperDerivedBoundedComparisonIso_unit Γ Q b n

/-- The existing canonical cohomology chart reads the same mapped CE total. -/
abbrev smallEtaleCETotalCanonicalCohomologyIso
    (Q : CochainComplex.InjectiveCartanEilenbergResolutionInt K)
    [Q.bicomplex.HasTotal (.down ℤ)]
    [(Γ.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)]
    (b : ℤ) [K.IsStrictlyGE b] (n : ℤ) :
    (Γ.rightMappedTotalInt K Q).homology n ≅
      (DerivedCategory.homologyFunctor Ab n).obj
        (RΓ.obj (Functor.boundedComplexDerivedPlus K b).obj) :=
  mappedProductTotalCanonicalCohomologyIso Γ Q b n

/-- The original CE augmentation gives the literal canonical sections unit. -/
@[reassoc]
theorem smallEtaleCETotalCanonicalCohomologyIso_unit
    (Q : CochainComplex.InjectiveCartanEilenbergResolutionInt K)
    [Q.bicomplex.HasTotal (.down ℤ)]
    [(Γ.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)]
    (b : ℤ) [K.IsStrictlyGE b] (n : ℤ) :
    HomologicalComplex.homologyMap (Q.mappedProductTotalAugmentation Γ) n ≫
        (smallEtaleCETotalCanonicalCohomologyIso.{u, w} X Q b n).hom =
      Γ.canonicalDerivedCoefficientCohomologyUnit K n :=
  mappedProductTotalCanonicalCohomologyIso_unit Γ Q b n

/-- The full derived image of the actual CE product total computes the
existing canonical total `RΓ` of the original complex. -/
def smallEtaleCECanonicalDerivedIso
    (Q : CochainComplex.InjectiveCartanEilenbergResolutionInt K)
    [Q.bicomplex.HasTotal (.down ℤ)]
    [(Γ.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)]
    (b : ℤ) [K.IsStrictlyGE b] :
    DerivedCategory.Q.obj (Γ.rightMappedTotalInt K Q) ≅
      RΓ.obj (DerivedCategory.Q.obj K) :=
  (DerivedCategory.quotientCompQhIso Ab).symm.app (Γ.rightMappedTotalInt K Q) ≪≫
    mappedProductTotalCanonicalDerivedIso Γ Q b ≪≫
      RΓ.mapIso ((DerivedCategory.quotientCompQhIso Sh).app K)

/-- At complex level the mapped CE augmentation is the same actual canonical
sections unit; the native quotient charts are retained on both sides. -/
@[reassoc]
theorem smallEtaleCECanonicalDerivedIso_unit
    (Q : CochainComplex.InjectiveCartanEilenbergResolutionInt K)
    [Q.bicomplex.HasTotal (.down ℤ)]
    [(Γ.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)]
    (b : ℤ) [K.IsStrictlyGE b] :
    DerivedCategory.Q.map (Q.mappedProductTotalAugmentation Γ) ≫
        (smallEtaleCECanonicalDerivedIso.{u, w} X Q b).hom =
      smallEtaleCanonicalTotalComplexUnit.{u, w} X K := by
  have hc := (DerivedCategory.quotientCompQhIso Ab).inv.naturality
    (Q.mappedProductTotalAugmentation Γ)
  dsimp only [smallEtaleCECanonicalDerivedIso, smallEtaleCanonicalTotalComplexUnit,
    Functor.canonicalTotalRightDerivedComplexUnit, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom]
  rw [← Category.assoc, ← Category.assoc, hc, Category.assoc,
    mappedProductTotalCanonicalDerivedIso_unit, coefficientDerivedChart_hom,
    Category.id_comp]
  simp only [Category.assoc]

/-- The original induced hyper-derived map reads the same native bounded
derived-sections map for independent source and target termwise bounds. -/
@[reassoc]
theorem smallEtaleCEFirstBoundedCohomologyIso_naturality
    (P : CochainComplex.InjectiveCartanEilenbergResolutionInt K)
    (Q : CochainComplex.InjectiveCartanEilenbergResolutionInt L)
    [P.bicomplex.HasTotal (.down ℤ)] [Q.bicomplex.HasTotal (.down ℤ)]
    [(Γ.op.mapBicomplexInt P.bicomplex).HasTotal (.down ℤ)]
    [(Γ.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)]
    (f : K ⟶ L) (w : Q.bicomplex ⟶ P.bicomplex)
    (hw : colZeroMap w ≫ P.aug = Q.aug ≫
      (HomologicalComplex.opFunctor Sh (.up ℤ)).map f.op)
    (b b' : ℤ) [K.IsStrictlyGE b] [L.IsStrictlyGE b'] (n : ℤ) :
    Γ.rightHyperDerivedBicomplexMapInt P Q w n ≫
        (smallEtaleCEFirstBoundedCohomologyIso.{u, w} X Q b' n).hom =
      (smallEtaleCEFirstBoundedCohomologyIso.{u, w} X P b n).hom ≫
        (DerivedCategory.Plus.homologyFunctor Ab n).map
          (Γ.rightDerivedFunctorPlus.map (Functor.boundedComplexDerivedPlusMap f b b')) :=
  rightHyperDerivedBoundedComparisonIso_naturality Γ P Q f w hw b b' n

/-- The full complex-level canonical comparison retains the original
certified CE lift and the actual `RΓ` image of the original complex map. -/
@[reassoc]
theorem smallEtaleCECanonicalDerivedIso_naturality
    (P : CochainComplex.InjectiveCartanEilenbergResolutionInt K)
    (Q : CochainComplex.InjectiveCartanEilenbergResolutionInt L)
    [P.bicomplex.HasTotal (.down ℤ)] [Q.bicomplex.HasTotal (.down ℤ)]
    [(Γ.op.mapBicomplexInt P.bicomplex).HasTotal (.down ℤ)]
    [(Γ.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)]
    (f : K ⟶ L) (w : Q.bicomplex ⟶ P.bicomplex)
    (hw : colZeroMap w ≫ P.aug = Q.aug ≫
      (HomologicalComplex.opFunctor Sh (.up ℤ)).map f.op)
    (b b' : ℤ) [K.IsStrictlyGE b] [L.IsStrictlyGE b'] :
    DerivedCategory.Q.map (mappedProductTotalComplexMap Γ P Q w) ≫
        (smallEtaleCECanonicalDerivedIso.{u, w} X Q b').hom =
      (smallEtaleCECanonicalDerivedIso.{u, w} X P b).hom ≫ RΓ.map (DerivedCategory.Q.map f) := by
  have hc := (DerivedCategory.quotientCompQhIso Ab).inv.naturality
    (mappedProductTotalComplexMap Γ P Q w)
  have hs := (DerivedCategory.quotientCompQhIso Sh).hom.naturality f
  dsimp only [smallEtaleCECanonicalDerivedIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom]
  rw [← Category.assoc, ← Category.assoc, hc, Category.assoc,
    mappedProductTotalCanonicalDerivedIso_naturality Γ P Q f w hw b b',
    Category.assoc, ← RΓ.map_comp, hs, RΓ.map_comp]
  simp only [Category.assoc]

end AlgebraicGeometry.Scheme.DerivedSections
