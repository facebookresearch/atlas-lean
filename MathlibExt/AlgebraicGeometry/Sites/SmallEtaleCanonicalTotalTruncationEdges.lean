/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleDerivedSectionsTruncationInfinityMaps
public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleBoundedCanonicalDerivedSections
public import
  MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusTotalTruncationEdges

/-!
# Small étale truncation edges under total derived sections

Let Sh be the abelian-group sheaf category on the small étale site, with
coefficient universe max u w, its Grothendieck abelian and enough-injective
structures, and the specified derived categories. Global K-injective resolutions
supply total RΓ. The bounded-to-total isomorphism identifies its maps on smart
truncations with the bounded derived-sections cohomology maps.

The horizontal formulas require connective inputs and nonnegative degrees. The
vertical formulas retain a cohomological lower bound and every integer degree.
Single-sheaf and shifted-single comparisons use the same unit-compatible
isomorphism and degree-zero augmentation. Scheme, coefficient and derived-category
universes retain their stated independent parameters.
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

/-- The full RΓ image of the lower-truncation projection. -/
abbrev smallEtaleCanonicalTotalTruncGEHomologyMap (K : DerivedCategory.Plus Sh) (n : ℤ) :
    (H n).obj (RΓ.obj K.obj) ⟶ (H n).obj (RΓ.obj ((t.truncGE n).obj K).obj) :=
  Γ.canonicalTotalTruncGEHomologyMap K n

/-- The full RΓ image of the upper-truncation inclusion. -/
abbrev smallEtaleCanonicalTotalTruncLEHomologyMap (K : DerivedCategory.Plus Sh) (n : ℤ) :
    (H n).obj (RΓ.obj ((t.truncLE 0).obj K).obj) ⟶ (H n).obj (RΓ.obj K.obj) :=
  Γ.canonicalTotalTruncLEHomologyMap K n

/-- The ordinary right-derived sheaf comparison through the same total chart. -/
abbrev smallEtaleCanonicalTotalSingleOrdinaryIso (n : ℕ) (A : Sh) :
    (H (n : ℤ)).obj (RΓ.obj ((S 0).obj A).obj) ≅ (Γ.rightDerived n).obj A :=
  Γ.canonicalTotalSingleOrdinaryIso n A

/-- The shifted-single comparison, normalized by the same zero unit. -/
abbrev smallEtaleCanonicalTotalSingleHomologyIsoSelf (n : ℤ) (A : Sh) :
    (H n).obj (RΓ.obj ((S n).obj A).obj) ≅ Γ.obj A :=
  Γ.canonicalTotalSingleHomologyIsoSelf n A

/-- The single-sheaf unit with canonical total cohomology as its target. -/
abbrev smallEtaleCanonicalTotalSingleUnit (n : ℤ) (A : Sh) :
    Γ.obj A ⟶ (H n).obj (RΓ.obj ((S n).obj A).obj) :=
  Γ.canonicalTotalSingleUnit n A

/-- The same single-to-lower-truncation map read in canonical total cohomology. -/
abbrev smallEtaleCanonicalTotalSingleToTruncGEHomologyIso (n : ℤ) (K : DerivedCategory.Plus Sh) :
    (H n).obj (RΓ.obj ((S n).obj ((HC n).obj K)).obj) ≅
      (H n).obj (RΓ.obj ((t.truncGE n).obj K).obj) :=
  Γ.canonicalTotalSingleToTruncGEHomologyIso n K

/-- The same horizontal infinity edge with its total abutment. -/
abbrev smallEtaleCanonicalTotalHorizontalInfinityEdge
    (n : ℕ) (K : DerivedCategory.Plus Sh) [K.IsGE 0] :
    (Γ.rightDerived n).obj ((HC 0).obj K) ⟶ (H (n : ℤ)).obj (RΓ.obj K.obj) :=
  Γ.canonicalTotalHorizontalInfinityEdge n K

/-- The same vertical infinity edge on the stated lower-bound domain. -/
abbrev smallEtaleCanonicalTotalVerticalInfinityEdge
    (K : DerivedCategory.Plus Sh) (b : ℤ) [K.IsGE b] (n : ℤ) :
    (H n).obj (RΓ.obj K.obj) ⟶ Γ.obj ((HC n).obj K) :=
  Γ.canonicalTotalVerticalInfinityEdge K b n

/-- The total lower projection is the transported bounded lower infinity factor. -/
theorem smallEtaleCanonicalTotalTruncGEHomologyMap_eq_P0InfinityFactor
    (K : DerivedCategory.Plus Sh) (b : ℤ) [K.IsGE b] (n : ℤ) :
    smallEtaleCanonicalTotalTruncGEHomologyMap.{u, w} X K n =
      (δ K n).inv ≫ smallEtaleDerivedSectionsTruncGEHomologyInfinityFactor.{u, w} X K b n ≫
        (δ ((t.truncGE n).obj K) n).hom :=
  Γ.canonicalTotalTruncGEHomologyMap_eq_infinityFactor K b n

/-- The total upper inclusion is the transported bounded horizontal infinity factor. -/
theorem smallEtaleCanonicalTotalTruncLEHomologyMap_eq_P0InfinityFactor
    (n : ℕ) (K : DerivedCategory.Plus Sh) [K.IsGE 0] :
    smallEtaleCanonicalTotalTruncLEHomologyMap.{u, w} X K (n : ℤ) =
      (δ ((t.truncLE 0).obj K) (n : ℤ)).inv ≫
        smallEtaleDerivedSectionsTruncLEHomologyInfinityFactor.{u, w} X n K ≫ (δ K (n : ℤ)).hom :=
  Γ.canonicalTotalTruncLEHomologyMap_eq_infinityFactor K n

/-- The single comparison and literal upper inclusion give the same horizontal edge. -/
theorem smallEtaleCanonicalTotalHorizontalTruncation_eq_infinityEdge
    (n : ℕ) (K : DerivedCategory.Plus Sh) [K.IsGE 0] :
    (smallEtaleCanonicalTotalSingleOrdinaryIso.{u, w} X n ((HC 0).obj K)).inv ≫
        (H (n : ℤ)).map (RΓ.map (DerivedCategory.Plus.singleH0TruncLEIso K).hom.hom) ≫
        smallEtaleCanonicalTotalTruncLEHomologyMap.{u, w} X K (n : ℤ) =
      smallEtaleCanonicalTotalHorizontalInfinityEdge.{u, w} X n K :=
  Γ.canonicalTotalHorizontalTruncation_eq_infinityEdge n K

/-- The literal lower projection and inverse single/unit charts give the vertical edge. -/
theorem smallEtaleCanonicalTotalVerticalTruncation_eq_infinityEdge
    (K : DerivedCategory.Plus Sh) (b : ℤ) [K.IsGE b] (n : ℤ) :
    smallEtaleCanonicalTotalTruncGEHomologyMap.{u, w} X K n ≫
        (smallEtaleCanonicalTotalSingleToTruncGEHomologyIso.{u, w} X n K).inv ≫
        (smallEtaleCanonicalTotalSingleHomologyIsoSelf.{u, w} X n ((HC n).obj K)).hom =
      smallEtaleCanonicalTotalVerticalInfinityEdge.{u, w} X K b n :=
  Γ.canonicalTotalVerticalTruncation_eq_infinityEdge K b n

/-- The full infinity map retains the exact bounded vertical client morphism. -/
theorem smallEtaleCanonicalTotalVerticalInfinityEdge_eq_P0
    (K : DerivedCategory.Plus Sh) (b : ℤ) [K.IsGE b] (n : ℤ) :
    smallEtaleCanonicalTotalVerticalInfinityEdge.{u, w} X K b n =
      (δ K n).inv ≫ smallEtaleDerivedSectionsVerticalIntegerInfinityEdge.{u, w} X K b n := rfl

/-- The full single-sheaf unit still gives the ordinary Γ augmentation. -/
@[reassoc]
theorem smallEtaleCanonicalTotalSingleUnit_zero_comp_ordinaryIso (A : Sh) :
    smallEtaleCanonicalTotalSingleUnit.{u, w} X 0 A ≫
        (smallEtaleCanonicalTotalSingleOrdinaryIso.{u, w} X 0 A).hom =
      Γ.toRightDerivedZero.app A :=
  Γ.canonicalTotalSingleUnit_zero_comp_ordinaryIso A

/-- The Γ singleton unit and single-to-truncation map transport together. -/
@[reassoc]
theorem smallEtaleCanonicalTotalSingleUnit_comp_singleToTruncGE_transport
    (n : ℤ) (K : DerivedCategory.Plus Sh) :
    smallEtaleCanonicalTotalSingleUnit.{u, w} X n ((HC n).obj K) ≫
        (smallEtaleCanonicalTotalSingleToTruncGEHomologyIso.{u, w} X n K).hom =
      (Γ.rightDerivedFunctorPlusSingleUnit n).app ((HC n).obj K) ≫
        (smallEtaleSingleToTruncGEHomologyIso.{u, w} X n K).hom ≫
        (δ ((t.truncGE n).obj K) n).hom :=
  Γ.canonicalTotalSingleUnit_comp_singleToTruncGE_transport n K

/-- The unit-normalized shifted singleton compares the same coefficient morphisms. -/
@[reassoc]
theorem smallEtaleCanonicalTotalSingleHomologyIsoSelf_naturality
    (n : ℤ) {A B : Sh} (f : A ⟶ B) :
    (H n).map (RΓ.map ((S n).map f).hom) ≫
        (smallEtaleCanonicalTotalSingleHomologyIsoSelf.{u, w} X n B).hom =
      (smallEtaleCanonicalTotalSingleHomologyIsoSelf.{u, w} X n A).hom ≫ Γ.map f :=
  Γ.canonicalTotalSingleHomologyIsoSelf_naturality n f

/-- Full lower-truncation cohomology retains the original truncated input map. -/
@[reassoc]
theorem smallEtaleCanonicalTotalTruncGEHomologyMap_naturality
    {K L : DerivedCategory.Plus Sh} (f : K ⟶ L) (n : ℤ) :
    (H n).map (RΓ.map f.hom) ≫ smallEtaleCanonicalTotalTruncGEHomologyMap.{u, w} X L n =
      smallEtaleCanonicalTotalTruncGEHomologyMap.{u, w} X K n ≫
        (H n).map (RΓ.map ((t.truncGE n).map f).hom) :=
  Γ.canonicalTotalTruncGEHomologyMap_naturality f n

/-- Full upper-truncation cohomology retains the original truncated input map. -/
@[reassoc]
theorem smallEtaleCanonicalTotalTruncLEHomologyMap_naturality
    {K L : DerivedCategory.Plus Sh} (f : K ⟶ L) (n : ℤ) :
    (H n).map (RΓ.map ((t.truncLE 0).map f).hom) ≫
        smallEtaleCanonicalTotalTruncLEHomologyMap.{u, w} X L n =
      smallEtaleCanonicalTotalTruncLEHomologyMap.{u, w} X K n ≫ (H n).map (RΓ.map f.hom) :=
  Γ.canonicalTotalTruncLEHomologyMap_naturality f n

/-- The same full vertical infinity edge is natural on the lower-bound domain. -/
@[reassoc]
theorem smallEtaleCanonicalTotalVerticalInfinityEdge_naturality
    {K L : DerivedCategory.Plus Sh} (f : K ⟶ L) (b n : ℤ) [K.IsGE b] [L.IsGE b] :
    (H n).map (RΓ.map f.hom) ≫ smallEtaleCanonicalTotalVerticalInfinityEdge.{u, w} X L b n =
      smallEtaleCanonicalTotalVerticalInfinityEdge.{u, w} X K b n ≫ Γ.map ((HC n).map f) :=
  Γ.canonicalTotalVerticalInfinityEdge_naturality f b n

/-- A different true lower bound produces the same full vertical infinity map. -/
theorem smallEtaleCanonicalTotalVerticalInfinityEdge_lowerBound_independent
    (K : DerivedCategory.Plus Sh) (b c n : ℤ) [K.IsGE b] [K.IsGE c] :
    smallEtaleCanonicalTotalVerticalInfinityEdge.{u, w} X K b n =
      smallEtaleCanonicalTotalVerticalInfinityEdge.{u, w} X K c n :=
  Γ.canonicalTotalVerticalInfinityEdge_lowerBound_independent K b c n

end AlgebraicGeometry.Scheme.DerivedSections
