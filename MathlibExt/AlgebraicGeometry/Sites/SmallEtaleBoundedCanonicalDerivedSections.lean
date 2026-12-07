/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleAbelianSheafInstances
public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusTotalComparison

/-!
# Bounded small étale derived sections and the actual canonical total model

The coefficients are arbitrary abelian sheaves on the small étale site. Scheme,
coefficient and the two derived-localization universes remain independent.
The canonical total `RΓ` is the existing K-injective total-right-derived functor.
Its restriction to the bounded derived category agrees naturally with the native
bounded right-derived sections functor and retains both actual universal units.

For `K.IsGE b`, the native injective model of `K.truncGE b` is compared to the
actual functorial K-injective model. The map is an earned homotopy equivalence.
Its termwise sections map therefore induces the displayed cohomology isomorphism
and the literal termwise-section unit equation. This uses additivity of sections,
without exactness of sections, quasi-coherence or an affine acyclicity premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u w vR vAb

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Scheme.DerivedSections

variable (X : Scheme.{u})

local notation "Ab" => AddCommGrpCat.{max u w}
local notation "Sh" => Sheaf X.smallEtaleTopology Ab
local notation "Γ" => Sheaf.Γ X.smallEtaleTopology Ab
local notation "Γc" => Γ.mapHomologicalComplex (.up ℤ)
local notation "qSh" => HomotopyCategory.quotient Sh (.up ℤ)
local notation "QhSh" => (DerivedCategory.Qh : HomotopyCategory Sh (.up ℤ) ⥤ DerivedCategory Sh)
local notation "QhAb" => (DerivedCategory.Qh : HomotopyCategory Ab (.up ℤ) ⥤ DerivedCategory Ab)
local notation "RΓ" => HomotopyCategory.KInjectiveResolution.totalRightDerived Sh
  (Γ.mapHomotopyCategory (.up ℤ) ⋙ QhAb)
local notation "J" => CochainComplex.kInjectiveResolutionFunctor Sh
local notation "ηJ" => CochainComplex.kInjectiveResolutionInclusion Sh

variable [HasDerivedCategory.{vR} Sh] [HasDerivedCategory.{vAb} Ab]

/-- Native bounded derived sections compared with the actual total functor. -/
abbrev smallEtaleBoundedCanonicalTotalIso :
    (Γ.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι) ≅
      (DerivedCategory.Plus.ι ⋙ RΓ) :=
  Γ.rightDerivedFunctorPlusTotalIso

/-- The actual canonical complex-level unit from termwise sections. -/
abbrev smallEtaleCanonicalTotalComplexUnit (K : CochainComplex Sh ℤ) :
    DerivedCategory.Q.obj (Γc.obj K) ⟶ RΓ.obj (DerivedCategory.Q.obj K) :=
  Γ.canonicalTotalRightDerivedComplexUnit K

/-- The literal native bounded cochain unit becomes that same total sections unit. -/
@[reassoc]
theorem smallEtaleBoundedCanonicalTotalIso_nativeCochainUnit (K : CochainComplex.Plus Sh) :
    (DerivedCategory.Plus.ι : DerivedCategory.Plus Ab ⥤ DerivedCategory Ab).map
        (Γ.rightDerivedFunctorPlusUnit.app K) ≫
        (smallEtaleBoundedCanonicalTotalIso.{u, w} X).hom.app (DerivedCategory.Plus.Q.obj K) =
      smallEtaleCanonicalTotalComplexUnit.{u, w} X K.obj :=
  Γ.rightDerivedFunctorPlusTotalIso_nativeCochainUnit K

/-- Cohomology of the actual bounded and canonical total derived sections. -/
abbrev smallEtaleBoundedCanonicalTotalCohomologyIso
    (K : DerivedCategory.Plus Sh) (n : ℤ) :
    (DerivedCategory.Plus.homologyFunctor Ab n).obj (Γ.rightDerivedFunctorPlus.obj K) ≅
      (DerivedCategory.homologyFunctor Ab n).obj (RΓ.obj K.obj) :=
  Γ.rightDerivedFunctorPlusTotalCohomologyIso K n

/-- Naturality uses the actual total RΓ map of the original bounded derived morphism. -/
@[reassoc]
theorem smallEtaleBoundedCanonicalTotalCohomologyIso_naturality
    {K L : DerivedCategory.Plus Sh} (f : K ⟶ L) (n : ℤ) :
    (DerivedCategory.Plus.homologyFunctor Ab n).map (Γ.rightDerivedFunctorPlus.map f) ≫
        (smallEtaleBoundedCanonicalTotalCohomologyIso.{u, w} X L n).hom =
      (smallEtaleBoundedCanonicalTotalCohomologyIso.{u, w} X K n).hom ≫
        (DerivedCategory.homologyFunctor Ab n).map (RΓ.map f.hom) :=
  Γ.rightDerivedFunctorPlusTotalCohomologyIso_naturality f n

/-- The actual native bounded injective model, with lower bound b. -/
abbrev smallEtaleNativeBoundedInjectiveModel (K : CochainComplex Sh ℤ) (b : ℤ) :
    CochainComplex Sh ℤ :=
  CochainComplex.nativeBoundedInjectiveModel K b

/-- The actual smart projection followed by the native injective augmentation. -/
abbrev smallEtaleNativeBoundedInjectiveModelUnit (K : CochainComplex Sh ℤ) (b : ℤ) :
    K ⟶ smallEtaleNativeBoundedInjectiveModel.{u, w} X K b :=
  CochainComplex.nativeBoundedInjectiveModelUnit K b

/-- The earned map to the actual FunctorialKInjectiveResolution target. -/
abbrev smallEtaleNativeBoundedToCanonicalResolution
    (K : CochainComplex Sh ℤ) (b : ℤ) [K.IsGE b] :
    smallEtaleNativeBoundedInjectiveModel.{u, w} X K b ⟶ J.obj K :=
  CochainComplex.nativeBoundedToFunctorialKInjective K b

/-- Native K-injectivity earns a homotopy equivalence of the two actual models. -/
theorem smallEtaleNativeBoundedToCanonicalResolution_homotopyEquivalence
    (K : CochainComplex Sh ℤ) (b : ℤ) [K.IsGE b] :
    HomologicalComplex.homotopyEquivalences Sh (.up ℤ)
      (smallEtaleNativeBoundedToCanonicalResolution.{u, w} X K b) :=
  CochainComplex.nativeBoundedToFunctorialKInjective_homotopyEquivalence K b

/-- Sections of the actual homotopy equivalence induce this literal cohomology map. -/
abbrev smallEtaleNativeBoundedToCanonicalSectionsHomologyIso
    (K : CochainComplex Sh ℤ) (b : ℤ) [K.IsGE b] (n : ℤ) :
    (Γc.obj (smallEtaleNativeBoundedInjectiveModel.{u, w} X K b)).homology n ≅
      (Γc.obj (J.obj K)).homology n :=
  CochainComplex.nativeBoundedToFunctorialCoefficientHomologyIso Γ K b n

/-- The actual bounded model computes native bounded derived sections. -/
abbrev smallEtaleNativeBoundedSectionsModelCohomologyIso
    (K : CochainComplex Sh ℤ) (b : ℤ) [K.IsGE b] (n : ℤ) :
    (Γc.obj (smallEtaleNativeBoundedInjectiveModel.{u, w} X K b)).homology n ≅
      (DerivedCategory.Plus.homologyFunctor Ab n).obj
        (Γ.rightDerivedFunctorPlus.obj (Functor.boundedComplexDerivedPlus K b)) :=
  Γ.rightDerivedFunctorPlusBoundedModelCohomologyIso K b n

/-- The actual termwise-sections unit, read through the native bounded model. -/
abbrev smallEtaleBoundedComplexCohomologyUnit
    (K : CochainComplex Sh ℤ) (b : ℤ) [K.IsGE b] (n : ℤ) :
    (Γc.obj K).homology n ⟶ (DerivedCategory.Plus.homologyFunctor Ab n).obj
      (Γ.rightDerivedFunctorPlus.obj (Functor.boundedComplexDerivedPlus K b)) :=
  Γ.rightDerivedFunctorPlusBoundedComplexCohomologyUnit K b n

/-- The bounded-to-total comparison preserves the original termwise-sections unit. -/
@[reassoc]
theorem smallEtaleBoundedComplexCohomologyUnit_total
    (K : CochainComplex Sh ℤ) (b : ℤ) [K.IsGE b] (n : ℤ) :
    smallEtaleBoundedComplexCohomologyUnit.{u, w} X K b n ≫
        (smallEtaleBoundedCanonicalTotalCohomologyIso.{u, w} X
          (Functor.boundedComplexDerivedPlus K b) n).hom =
      Γ.canonicalDerivedCoefficientCohomologyUnit K n :=
  Γ.rightDerivedFunctorPlusBoundedComplexCohomologyUnit_total K b n

/-- The actual resolution-defined sections unit equals the original native bounded unit. -/
theorem smallEtaleBoundedComplexCohomologyUnit_eq_native
    (K : CochainComplex.Plus Sh) (b : ℤ) [K.obj.IsGE b] (n : ℤ) :
    smallEtaleBoundedComplexCohomologyUnit.{u, w} X K.obj b n =
      Γ.rightDerivedFunctorPlusNativeCohomologyUnit K n :=
  Γ.rightDerivedFunctorPlusBoundedComplexCohomologyUnit_eq_native K b n

/-- The native model's actual sections map reads the original bounded derived input map. -/
@[reassoc]
theorem smallEtaleNativeBoundedSectionsModelCohomologyIso_naturality
    {K L : CochainComplex Sh ℤ} (f : K ⟶ L) (b b' : ℤ) [K.IsGE b] [L.IsGE b'] (n : ℤ) :
    HomologicalComplex.homologyMap
        (Γc.map (CochainComplex.nativeBoundedInjectiveModelMap f b b')) n ≫
        (smallEtaleNativeBoundedSectionsModelCohomologyIso.{u, w} X L b' n).hom =
      (smallEtaleNativeBoundedSectionsModelCohomologyIso.{u, w} X K b n).hom ≫
        (DerivedCategory.Plus.homologyFunctor Ab n).map
          (Γ.rightDerivedFunctorPlus.map (Functor.boundedComplexDerivedPlusMap f b b')) :=
  Γ.rightDerivedFunctorPlusBoundedModelCohomologyIso_naturality f b b' n

/-- Termwise sections and actual bounded derived maps retain the same literal unit square. -/
@[reassoc]
theorem smallEtaleBoundedComplexCohomologyUnit_naturality
    {K L : CochainComplex Sh ℤ} (f : K ⟶ L) (b b' : ℤ) [K.IsGE b] [L.IsGE b'] (n : ℤ) :
    HomologicalComplex.homologyMap (Γc.map f) n ≫
        smallEtaleBoundedComplexCohomologyUnit.{u, w} X L b' n =
      smallEtaleBoundedComplexCohomologyUnit.{u, w} X K b n ≫
        (DerivedCategory.Plus.homologyFunctor Ab n).map
          (Γ.rightDerivedFunctorPlus.map (Functor.boundedComplexDerivedPlusMap f b b')) :=
  Γ.rightDerivedFunctorPlusBoundedComplexCohomologyUnit_naturality f b b' n

/-- Both actual augmentations retain their literal mapped-sections cohomology equation. -/
@[reassoc]
theorem smallEtaleNativeBoundedToCanonicalSectionsHomologyIso_unit
    (K : CochainComplex Sh ℤ) (b : ℤ) [K.IsGE b] (n : ℤ) :
    HomologicalComplex.homologyMap
        (Γc.map (smallEtaleNativeBoundedInjectiveModelUnit.{u, w} X K b)) n ≫
        (smallEtaleNativeBoundedToCanonicalSectionsHomologyIso.{u, w} X K b n).hom =
      HomologicalComplex.homologyMap (Γc.map (ηJ.app K)) n :=
  CochainComplex.nativeBoundedToFunctorialCoefficientHomologyIso_unit Γ K b n

/-- The natural derived comparison reads the same actual coefficient-model map. -/
theorem smallEtaleNativeBoundedSectionsModelCohomologyIso_factory
    (K : CochainComplex Sh ℤ) (b : ℤ) [K.IsGE b] (n : ℤ) :
    smallEtaleNativeBoundedSectionsModelCohomologyIso.{u, w} X K b n ≪≫
        smallEtaleBoundedCanonicalTotalCohomologyIso.{u, w} X
          (Functor.boundedComplexDerivedPlus K b) n =
      smallEtaleNativeBoundedToCanonicalSectionsHomologyIso.{u, w} X K b n ≪≫
        Γ.canonicalRightDerivedCoefficientModelCohomologyIso (ηJ.app K) n :=
  Γ.rightDerivedFunctorPlusBoundedModelCohomologyIso_factory K b n

/-- The same sections comparison commutes with maps and two independent lower bounds. -/
@[reassoc]
theorem smallEtaleNativeBoundedToCanonicalSectionsHomologyIso_naturality
    {K L : CochainComplex Sh ℤ} (f : K ⟶ L) (b b' : ℤ) [K.IsGE b] [L.IsGE b'] (n : ℤ) :
    HomologicalComplex.homologyMap
        (Γc.map (CochainComplex.nativeBoundedInjectiveModelMap f b b')) n ≫
        (smallEtaleNativeBoundedToCanonicalSectionsHomologyIso.{u, w} X L b' n).hom =
      (smallEtaleNativeBoundedToCanonicalSectionsHomologyIso.{u, w} X K b n).hom ≫
        HomologicalComplex.homologyMap (Γc.map (J.map f)) n :=
  CochainComplex.nativeBoundedToFunctorialCoefficientHomologyIso_naturality Γ f b b' n

end AlgebraicGeometry.Scheme.DerivedSections
