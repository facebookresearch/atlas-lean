/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import MathlibExt.Algebra.Category.ModuleCat.ScalarExtensionSquareRightDerived

/-!
# Mixed extension and restriction across a coefficient square

For a commuting square of commutative ring maps, the restriction-square
isomorphism has an adjunction mate from extension after restriction to
restriction after extension. Its unit and counit formulas retain the original
coefficient maps. A scalar multiple of a unit maps to the corresponding scalar
multiple after the ring map.

When the two extensions are exact, their ordinary right-derived readers
intertwine this mixed comparison in every degree. Coefficient localization
provides the required exactness. The mixed comparison is a morphism, so these
formulas also apply when further localization kills a nonzero coefficient class.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uR uS uR' uS' v uC vC

namespace ModuleCat

variable {R : Type uR} [CommRing R] {S : Type uS} [CommRing S]
  {R' : Type uR'} [CommRing R'] {S' : Type uS'} [CommRing S']
  (f : R →+* S) (r : R →+* R') (g : R' →+* S') (s : S →+* S')
  (h : g.comp r = s.comp f)

local notation "MR" => ModuleCat.{max v uR uS uR' uS'} R
local notation "MS" => ModuleCat.{max v uR uS uR' uS'} S
local notation "MR'" => ModuleCat.{max v uR uS uR' uS'} R'
local notation "MS'" => ModuleCat.{max v uR uS uR' uS'} S'
local notation "Lf" => (extendScalars f : MR ⥤ MS)
local notation "Lg" => (extendScalars g : MR' ⥤ MS')
local notation "Rf" => (restrictScalars f : MS ⥤ MR)
local notation "Rr" => (restrictScalars r : MR' ⥤ MR)
local notation "Rg" => (restrictScalars g : MS' ⥤ MR')
local notation "Rs" => (restrictScalars s : MS' ⥤ MS)
local notation "ρ" => (restrictScalarsSquareIso f r g s h : Rg ⋙ Rr ≅ Rs ⋙ Rf)
local notation "af" => (extendRestrictScalarsAdj f : Lf ⊣ Rf)
local notation "ag" => (extendRestrictScalarsAdj g : Lg ⊣ Rg)

/-- The mate of the original restriction square compares extension after
restriction with restriction after extension. -/
def extendRestrictScalarsSquareMap : Rr ⋙ Lf ⟶ Lg ⋙ Rs := by
  let a : Lg ⊣ Rg := extendRestrictScalarsAdj g
  let b : Lf ⊣ Rf := extendRestrictScalarsAdj f
  exact (mateEquiv a b).symm ρ.hom

local notation "β" => extendRestrictScalarsSquareMap f r g s h

/-- The mixed comparison carries the original extension unit to the original
unit on the other path through the coefficient square. -/
@[reassoc]
theorem extendRestrictScalarsSquareMap_unit (M : MR') :
    Rr.map (ag.unit.app M) ≫ ρ.hom.app (Lg.obj M) =
      af.unit.app (Rr.obj M) ≫ Rf.map (β.app M) := by
  exact unit_mateEquiv_symm ag af ρ.hom M

/-- The two original counits agree after the restriction-square map and its
mixed extension/restriction mate. -/
@[reassoc]
theorem extendRestrictScalarsSquareMap_counit (N : MS') :
    Lf.map (ρ.hom.app N) ≫ af.counit.app (Rs.obj N) =
      β.app (Rg.obj N) ≫ Rs.map (ag.counit.app N) := by
  exact mateEquiv_counit_symm ag af ρ.hom N

/-- On every original module element, the mixed comparison sends the first
native tensor unit to the native tensor unit on the other path. -/
theorem extendRestrictScalarsSquareMap_unit_apply (M : MR') (m : M) :
    β.app M (af.unit.app (Rr.obj M) m) = ag.unit.app M m := by
  have hu := extendRestrictScalarsSquareMap_unit f r g s h M
  exact (congrArg (fun k => k m) hu).symm

/-- A scalar multiple of an original unit is transported by the actual ring
map `s`, including arbitrary torsion coefficient modules. -/
theorem extendRestrictScalarsSquareMap_smul_unit_apply (M : MR') (a : S) (m : M) :
    β.app M (a • af.unit.app (Rr.obj M) m) =
      (s a • ag.unit.app M m : Lg.obj M) := by
  rw [map_smul, extendRestrictScalarsSquareMap_unit_apply]
  rfl

section DerivedUnits

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]

/-- Ordinary right derivation preserves the mixed unit square with its two
original extension units and the actual restriction-square transformation. -/
@[reassoc]
theorem rightDerived_extendRestrictScalarsSquareMap_unit
    (F : C ⥤ MR') [F.Additive] (n : ℕ) (X : C) :
    (NatTrans.rightDerived (whiskerLeft F (whiskerRight ag.unit Rr)) n).app X ≫
        (NatTrans.rightDerived (whiskerLeft (F ⋙ Lg) ρ.hom) n).app X =
      (NatTrans.rightDerived (whiskerLeft (F ⋙ Rr) af.unit) n).app X ≫
        (NatTrans.rightDerived (whiskerLeft F (whiskerRight β Rf)) n).app X := by
  have hu : whiskerLeft F (whiskerRight ag.unit Rr) ≫
      whiskerLeft (F ⋙ Lg) ρ.hom =
      whiskerLeft (F ⋙ Rr) af.unit ≫ whiskerLeft F (whiskerRight β Rf) := by
    apply NatTrans.ext
    funext Y
    exact extendRestrictScalarsSquareMap_unit f r g s h (F.obj Y)
  simpa only [NatTrans.rightDerived_comp, NatTrans.comp_app] using
    congrArg (fun α => (NatTrans.rightDerived α n).app X) hu

/-- The mixed coefficient comparison preserves the original degree-zero
maps before applying the exact-target computing readers. -/
@[reassoc]
theorem toRightDerivedZero_extendRestrictScalarsSquareMap
    (F : C ⥤ MR') [F.Additive] (X : C) :
    (F ⋙ (Rr ⋙ Lf)).toRightDerivedZero.app X ≫
        (NatTrans.rightDerived (whiskerLeft F β) 0).app X =
      β.app (F.obj X) ≫ (F ⋙ (Lg ⋙ Rs)).toRightDerivedZero.app X :=
  NatTrans.rightDerived_toRightDerivedZero (whiskerLeft F β) X

end DerivedUnits

section ExactExtensions

variable [PreservesFiniteLimits Lf] [PreservesFiniteColimits Lf]
  [PreservesFiniteLimits Lg] [PreservesFiniteColimits Lg]
  {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]

/-- The mixed coefficient morphism intertwines both successive ordinary
right-derived readers when the two scalar extensions are exact. -/
@[reassoc]
theorem rightDerived_extendRestrictScalarsSquareMap_compare
    (F : C ⥤ MR') [F.Additive] (n : ℕ) (X : C) :
    (NatTrans.rightDerived (whiskerLeft F β) n).app X ≫
        ((F ⋙ Lg).rightDerivedCompIso Rs n).hom.app X ≫
        Rs.map ((F.rightDerivedCompIso Lg n).hom.app X) =
      ((F ⋙ Rr).rightDerivedCompIso Lf n).hom.app X ≫
        Lf.map ((F.rightDerivedCompIso Rr n).hom.app X) ≫
        β.app ((F.rightDerived n).obj X) := by
  have hb := Functor.rightDerivedCompIso_hom_naturality_target_app F
    (Rr ⋙ Lf) (Lg ⋙ Rs) β n X
  rw [Functor.rightDerivedCompIso_comp_hom_app F Lg Rs n X,
    Functor.rightDerivedCompIso_comp_hom_app F Rr Lf n X] at hb
  exact hb

end ExactExtensions

section LocalizationExtensions

local instance : Algebra R S := f.toAlgebra
local instance : Algebra R' S' := g.toAlgebra

variable (Mf : Submonoid R) (Mg : Submonoid R')
  [IsLocalization Mf S] [IsLocalization Mg S']

local instance : PreservesFiniteLimits Lf :=
  (extendScalars_finiteExact_of_isLocalization f Mf).1
local instance : PreservesFiniteColimits Lf :=
  (extendScalars_finiteExact_of_isLocalization f Mf).2
local instance : PreservesFiniteLimits Lg :=
  (extendScalars_finiteExact_of_isLocalization g Mg).1
local instance : PreservesFiniteColimits Lg :=
  (extendScalars_finiteExact_of_isLocalization g Mg).2

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]

include Mf Mg

/-- Coefficient localization earns the mixed derived reader law for arbitrary
module-valued additive coefficient functors. -/
@[reassoc]
theorem rightDerived_localization_extendRestrictScalarsSquareMap_compare
    (F : C ⥤ MR') [F.Additive] (n : ℕ) (X : C) :
    (NatTrans.rightDerived (whiskerLeft F β) n).app X ≫
        ((F ⋙ Lg).rightDerivedCompIso Rs n).hom.app X ≫
        Rs.map ((F.rightDerivedCompIso Lg n).hom.app X) =
      ((F ⋙ Rr).rightDerivedCompIso Lf n).hom.app X ≫
        Lf.map ((F.rightDerivedCompIso Rr n).hom.app X) ≫
        β.app ((F.rightDerived n).obj X) := by
  exact rightDerived_extendRestrictScalarsSquareMap_compare f r g s h F n X

end LocalizationExtensions

end ModuleCat
