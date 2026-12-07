/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleCanonicalTotalTruncationEdges

/-!
# Degree-two and degree-three clients of the exact P0/P1 source integration

The input category is arbitrary abelian sheaves on the same small étale site.
These clients retain the original P0 maps, the actual P1 cohomology isomorphism,
true lower-bound hypotheses, connective horizontal inputs, and independent
scheme/coefficient/derived universes. Their statements concern literal maps,
including inverse singleton comparisons and the actual singleton unit.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u w vR vAb

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.DerivedSections

namespace MathlibExtTest.SmallEtaleCanonicalTotalTruncationEdges

variable (X : AlgebraicGeometry.Scheme.{u})

local notation "Ab" => AddCommGrpCat.{max u w}
local notation "Sh" => Sheaf X.smallEtaleTopology Ab
local notation "Γ" => Sheaf.Γ X.smallEtaleTopology Ab
local notation "H" => DerivedCategory.homologyFunctor Ab
local notation "HC" => DerivedCategory.Plus.homologyFunctor Sh
local notation "S" => DerivedCategory.Plus.singleFunctor Sh
local notation "t" => DerivedCategory.Plus.TStructure.t (C := Sh)
local notation "RΓ" => HomotopyCategory.KInjectiveResolution.totalRightDerived Sh
  (Γ.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh)
local notation "δ" => smallEtaleBoundedCanonicalTotalCohomologyIso.{u, w} X

variable [HasDerivedCategory.{vR} Sh] [HasDerivedCategory.{vAb} Ab]

local instance : PreservesFiniteLimits Γ := by
  letI : PreservesLimitsOfSize.{0, 0} Γ :=
    (constantSheafΓAdj X.smallEtaleTopology Ab).rightAdjoint_preservesLimits
  infer_instance

/-- Degree two: the actual lower projection is the exact frozen P0 infinity factor. -/
example (K : DerivedCategory.Plus Sh) (b : ℤ) [K.IsGE b] :
    smallEtaleCanonicalTotalTruncGEHomologyMap.{u, w} X K 2 =
      (δ K 2).inv ≫ smallEtaleDerivedSectionsTruncGEHomologyInfinityFactor.{u, w} X K b 2 ≫
        (δ ((t.truncGE 2).obj K) 2).hom :=
  smallEtaleCanonicalTotalTruncGEHomologyMap_eq_P0InfinityFactor.{u, w} X K b 2

/-- Degree three: the actual lower projection and inverse singleton charts give the same edge. -/
example (K : DerivedCategory.Plus Sh) (b : ℤ) [K.IsGE b] :
    smallEtaleCanonicalTotalTruncGEHomologyMap.{u, w} X K 3 ≫
        (smallEtaleCanonicalTotalSingleToTruncGEHomologyIso.{u, w} X 3 K).inv ≫
        (smallEtaleCanonicalTotalSingleHomologyIsoSelf.{u, w} X 3 ((HC 3).obj K)).hom =
      smallEtaleCanonicalTotalVerticalInfinityEdge.{u, w} X K b 3 :=
  smallEtaleCanonicalTotalVerticalTruncation_eq_infinityEdge.{u, w} X K b 3

/-- Degree two: the actual upper inclusion and ordinary single-sheaf chart give the same edge. -/
example (K : DerivedCategory.Plus Sh) [K.IsGE 0] :
    (smallEtaleCanonicalTotalSingleOrdinaryIso.{u, w} X 2 ((HC 0).obj K)).inv ≫
        (H 2).map (RΓ.map (DerivedCategory.Plus.singleH0TruncLEIso K).hom.hom) ≫
        smallEtaleCanonicalTotalTruncLEHomologyMap.{u, w} X K 2 =
      smallEtaleCanonicalTotalHorizontalInfinityEdge.{u, w} X 2 K :=
  smallEtaleCanonicalTotalHorizontalTruncation_eq_infinityEdge.{u, w} X 2 K

/-- Degree three: the actual upper inclusion is the exact frozen P0 horizontal infinity factor. -/
example (K : DerivedCategory.Plus Sh) [K.IsGE 0] :
    smallEtaleCanonicalTotalTruncLEHomologyMap.{u, w} X K 3 =
      (δ ((t.truncLE 0).obj K) 3).inv ≫
        smallEtaleDerivedSectionsTruncLEHomologyInfinityFactor.{u, w} X 3 K ≫ (δ K 3).hom :=
  smallEtaleCanonicalTotalTruncLEHomologyMap_eq_P0InfinityFactor.{u, w} X 3 K

/-- Degree two: naturality retains the actual derived and cohomology-sheaf maps. -/
example {K L : DerivedCategory.Plus Sh} (f : K ⟶ L) (b : ℤ) [K.IsGE b] [L.IsGE b] :
    (H 2).map (RΓ.map f.hom) ≫ smallEtaleCanonicalTotalVerticalInfinityEdge.{u, w} X L b 2 =
      smallEtaleCanonicalTotalVerticalInfinityEdge.{u, w} X K b 2 ≫ Γ.map ((HC 2).map f) :=
  smallEtaleCanonicalTotalVerticalInfinityEdge_naturality.{u, w} X f b 2

/-- Degree-three coefficient unit and native single-to-truncation map transport literally. -/
example (K : DerivedCategory.Plus Sh) (b : ℤ) [K.IsGE b] :
    smallEtaleCanonicalTotalSingleUnit.{u, w} X 3 ((HC 3).obj K) ≫
        (smallEtaleCanonicalTotalSingleToTruncGEHomologyIso.{u, w} X 3 K).hom =
      (Γ.rightDerivedFunctorPlusSingleUnit 3).app ((HC 3).obj K) ≫
        (smallEtaleSingleToTruncGEHomologyIso.{u, w} X 3 K).hom ≫
        (δ ((t.truncGE 3).obj K) 3).hom :=
  smallEtaleCanonicalTotalSingleUnit_comp_singleToTruncGE_transport.{u, w} X 3 K

/-- The degree-two cohomology sheaf's actual zero unit retains the ordinary Γ augmentation. -/
example (K : DerivedCategory.Plus Sh) (b : ℤ) [K.IsGE b] :
    smallEtaleCanonicalTotalSingleUnit.{u, w} X 0 ((HC 2).obj K) ≫
        (smallEtaleCanonicalTotalSingleOrdinaryIso.{u, w} X 0 ((HC 2).obj K)).hom =
      Γ.toRightDerivedZero.app ((HC 2).obj K) :=
  smallEtaleCanonicalTotalSingleUnit_zero_comp_ordinaryIso.{u, w} X ((HC 2).obj K)

/-- The degree-three singleton normalization is the transported shift and actual total zero unit. -/
example (K : DerivedCategory.Plus Sh) (b : ℤ) [K.IsGE b] :
    smallEtaleCanonicalTotalSingleHomologyIsoSelf.{u, w} X 3 ((HC 3).obj K) =
      Γ.canonicalTotalSingleHomologyIsoZero 3 ((HC 3).obj K) ≪≫
        (asIso (smallEtaleCanonicalTotalSingleUnit.{u, w} X 0 ((HC 3).obj K))).symm :=
  Γ.canonicalTotalSingleHomologyIsoSelf_eq_shift_zeroUnit 3 ((HC 3).obj K)

/-- The degree-two sheaf coefficient chart reads the actual canonical total unit. -/
example (K : DerivedCategory.Plus Sh) (b : ℤ) [K.IsGE b] :
    smallEtaleCanonicalTotalSingleUnit.{u, w} X 0 ((HC 2).obj K) =
      Γ.rightDerivedFunctorPlusSingleUnitZeroSourceIso.inv.app ((HC 2).obj K) ≫
        (H 0).map ((HomotopyCategory.KInjectiveResolution.totalRightDerivedUnit Sh
          (Γ.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh)).app
            ((HomotopyCategory.Plus.singleFunctor Sh 0).obj ((HC 2).obj K)).obj) ≫
        (Γ.canonicalTotalSingleUnitZeroTargetIso ((HC 2).obj K)).hom :=
  Γ.canonicalTotalSingleUnit_zero_actualUnit ((HC 2).obj K)

end MathlibExtTest.SmallEtaleCanonicalTotalTruncationEdges
