/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleBoundedCanonicalDerivedSections

/-!
# Degree-two and degree-three clients of actual bounded-to-total derived sections

These clients retain arbitrary abelian small étale sheaves and independent
scheme, coefficient and derived universes. Their source and target models are
constructed by the native bounded resolution and actual functorial K-injective
factory. The cases read augmentation maps, the original canonical unit, and
both induced coefficient and derived maps. No target comparison or unit
identity is an input hypothesis.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u w vR vAb

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.DerivedSections

namespace MathlibExtTest.SmallEtaleBoundedCanonicalDerivedSections

variable (X : AlgebraicGeometry.Scheme.{u})

local notation "Ab" => AddCommGrpCat.{max u w}
local notation "Sh" => Sheaf X.smallEtaleTopology Ab
local notation "Γ" => Sheaf.Γ X.smallEtaleTopology Ab
local notation "Γc" => Γ.mapHomologicalComplex (.up ℤ)
local notation "J" => CochainComplex.kInjectiveResolutionFunctor Sh
local notation "ηJ" => CochainComplex.kInjectiveResolutionInclusion Sh
local notation "QhAb" => (DerivedCategory.Qh : HomotopyCategory Ab (.up ℤ) ⥤ DerivedCategory Ab)
local notation "RΓ" => HomotopyCategory.KInjectiveResolution.totalRightDerived Sh
  (Γ.mapHomotopyCategory (.up ℤ) ⋙ QhAb)

variable [HasDerivedCategory.{vR} Sh] [HasDerivedCategory.{vAb} Ab]

/-- Degree two: the two actual mapped augmentations agree after the earned model map. -/
example (K : CochainComplex Sh ℤ) (b : ℤ) [K.IsGE b] :
    HomologicalComplex.homologyMap
        (Γc.map (smallEtaleNativeBoundedInjectiveModelUnit.{u, w} X K b)) 2 ≫
        (smallEtaleNativeBoundedToCanonicalSectionsHomologyIso.{u, w} X K b 2).hom =
      HomologicalComplex.homologyMap (Γc.map (ηJ.app K)) 2 :=
  smallEtaleNativeBoundedToCanonicalSectionsHomologyIso_unit.{u, w} X K b 2

/-- Degree three: the actual bounded unit becomes the existing canonical total unit. -/
example (K : CochainComplex Sh ℤ) (b : ℤ) [K.IsGE b] :
    smallEtaleBoundedComplexCohomologyUnit.{u, w} X K b 3 ≫
        (smallEtaleBoundedCanonicalTotalCohomologyIso.{u, w} X
          (Functor.boundedComplexDerivedPlus K b) 3).hom =
      Γ.canonicalDerivedCoefficientCohomologyUnit K 3 :=
  smallEtaleBoundedComplexCohomologyUnit_total.{u, w} X K b 3

/-- A degree-two singleton sheaf map induces the same comparison square on actual models. -/
example {S T : Sh} (f : S ⟶ T) :
    let K := (CochainComplex.singleFunctor Sh 2).obj S
    let L := (CochainComplex.singleFunctor Sh 2).obj T
    let φ := (CochainComplex.singleFunctor Sh 2).map f
    HomologicalComplex.homologyMap
        (Γc.map (CochainComplex.nativeBoundedInjectiveModelMap φ 2 2)) 2 ≫
        (smallEtaleNativeBoundedToCanonicalSectionsHomologyIso.{u, w} X L 2 2).hom =
      (smallEtaleNativeBoundedToCanonicalSectionsHomologyIso.{u, w} X K 2 2).hom ≫
        HomologicalComplex.homologyMap (Γc.map (J.map φ)) 2 := by
  dsimp only
  exact smallEtaleNativeBoundedToCanonicalSectionsHomologyIso_naturality.{u, w} X
    ((CochainComplex.singleFunctor Sh 2).map f) 2 2 2

/-- Degree-three derived-map compatibility allows two different lower-bound domains. -/
example {K L : CochainComplex Sh ℤ} (f : K ⟶ L) (b b' : ℤ) [K.IsGE b] [L.IsGE b'] :
    (DerivedCategory.Plus.homologyFunctor Ab 3).map
        (Γ.rightDerivedFunctorPlus.map (Functor.boundedComplexDerivedPlusMap f b b')) ≫
        (smallEtaleBoundedCanonicalTotalCohomologyIso.{u, w} X
          (Functor.boundedComplexDerivedPlus L b') 3).hom =
      (smallEtaleBoundedCanonicalTotalCohomologyIso.{u, w} X
        (Functor.boundedComplexDerivedPlus K b) 3).hom ≫
        (DerivedCategory.homologyFunctor Ab 3).map
          (RΓ.map ((DerivedCategory.Qh :
            HomotopyCategory Sh (.up ℤ) ⥤ DerivedCategory Sh).map
              ((HomotopyCategory.quotient Sh (.up ℤ)).map f))) :=
  smallEtaleBoundedCanonicalTotalCohomologyIso_naturality.{u, w} X
    (Functor.boundedComplexDerivedPlusMap f b b') 3

/-- The actual bounded and actual factory charts agree in degree two. -/
example (K : CochainComplex Sh ℤ) (b : ℤ) [K.IsGE b] :
    smallEtaleNativeBoundedSectionsModelCohomologyIso.{u, w} X K b 2 ≪≫
        smallEtaleBoundedCanonicalTotalCohomologyIso.{u, w} X
          (Functor.boundedComplexDerivedPlus K b) 2 =
      smallEtaleNativeBoundedToCanonicalSectionsHomologyIso.{u, w} X K b 2 ≪≫
        Γ.canonicalRightDerivedCoefficientModelCohomologyIso (ηJ.app K) 2 :=
  smallEtaleNativeBoundedSectionsModelCohomologyIso_factory.{u, w} X K b 2

/-- Degree two reads the literal native cochain unit through the same total comparison. -/
example (K : CochainComplex.Plus Sh) :
    (DerivedCategory.homologyFunctor Ab 2).map
        ((DerivedCategory.Plus.ι : DerivedCategory.Plus Ab ⥤ DerivedCategory Ab).map
          (Γ.rightDerivedFunctorPlusUnit.app K)) ≫
        (DerivedCategory.homologyFunctor Ab 2).map
          ((smallEtaleBoundedCanonicalTotalIso.{u, w} X).hom.app
            (DerivedCategory.Plus.Q.obj K)) =
      (DerivedCategory.homologyFunctor Ab 2).map
        (smallEtaleCanonicalTotalComplexUnit.{u, w} X K.obj) := by
  simpa only [Functor.map_comp] using
    congrArg (DerivedCategory.homologyFunctor Ab 2).map
      (smallEtaleBoundedCanonicalTotalIso_nativeCochainUnit.{u, w} X K)

end MathlibExtTest.SmallEtaleBoundedCanonicalDerivedSections
