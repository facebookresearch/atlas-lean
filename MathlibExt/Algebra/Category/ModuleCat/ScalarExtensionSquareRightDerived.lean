/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import MathlibExt.Algebra.Category.ModuleCat.LocalizationRightDerivedComparison
public import MathlibExt.CategoryTheory.Abelian.RightDerived.Precomposition

/-!
# Commuting coefficient squares and ordinary right derivation

For a commuting square of commutative ring maps, the two restrictions of
scalars agree through their composition isomorphisms. Taking the adjunction
mate identifies the two successive scalar extensions and preserves their
composite units and counits.

When the four scalar extensions are exact, this coefficient-square isomorphism
intertwines the two-step ordinary right-derived comparisons in every degree.
Localization of the coefficient rings supplies the exactness instances.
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
local notation "Lr" => (extendScalars r : MR ⥤ MR')
local notation "Lg" => (extendScalars g : MR' ⥤ MS')
local notation "Ls" => (extendScalars s : MS ⥤ MS')
local notation "Rf" => (restrictScalars f : MS ⥤ MR)
local notation "Rr" => (restrictScalars r : MR' ⥤ MR)
local notation "Rg" => (restrictScalars g : MS' ⥤ MR')
local notation "Rs" => (restrictScalars s : MS' ⥤ MS)

/-- In a commuting ring square, restriction through `g` then `r` agrees with
restriction through `s` then `f`, by composition and equality of ring maps. -/
def restrictScalarsSquareIso : Rg ⋙ Rr ≅ Rs ⋙ Rf :=
  (restrictScalarsComp r g).symm ≪≫ restrictScalarsCongr h ≪≫ restrictScalarsComp f s

/-- The mate of the restriction square identifies extension through `f` then
`s` with extension through `r` then `g`. -/
def extendScalarsSquareIso : Lf ⋙ Ls ≅ Lr ⋙ Lg := by
  let a : (Lr ⋙ Lg) ⊣ (Rg ⋙ Rr) :=
    (extendRestrictScalarsAdj r).comp (extendRestrictScalarsAdj g)
  let b : (Lf ⋙ Ls) ⊣ (Rs ⋙ Rf) :=
    (extendRestrictScalarsAdj f).comp (extendRestrictScalarsAdj s)
  exact (conjugateIsoEquiv a b).symm (restrictScalarsSquareIso f r g s h)

local notation "ρ" => restrictScalarsSquareIso f r g s h
local notation "θ" => extendScalarsSquareIso f r g s h
local notation "a" => (extendRestrictScalarsAdj r).comp (extendRestrictScalarsAdj g)
local notation "b" => (extendRestrictScalarsAdj f).comp (extendRestrictScalarsAdj s)

/-- The restriction square and its extension mate carry the composite
adjunction unit to the same map into the two-step extended/restricted module. -/
@[reassoc]
theorem extendScalarsSquareIso_unit (X : MR) :
    a.unit.app X ≫ ρ.hom.app ((Lr ⋙ Lg).obj X) =
      b.unit.app X ≫ (Rs ⋙ Rf).map (θ.hom.app X) := by
  exact unit_conjugateEquiv_symm a b ρ.hom X

/-- The extension mate and restriction square carry the composite counit to
the same map from the two-step restricted/extended module. -/
@[reassoc]
theorem extendScalarsSquareIso_counit (Y : MS') :
    (Lf ⋙ Ls).map (ρ.hom.app Y) ≫ b.counit.app Y =
      θ.hom.app ((Rg ⋙ Rr).obj Y) ≫ a.counit.app Y := by
  exact conjugateEquiv_counit_symm a b ρ.hom Y

section DerivedUnits

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]

/-- Applying ordinary right derivation to the unit square preserves its two
original unit maps and the coefficient transformations induced by `ρ` and `θ`. -/
@[reassoc]
theorem rightDerived_scalar_square_unit (F : C ⥤ MR) [F.Additive] (n : ℕ) (X : C) :
    (NatTrans.rightDerived (whiskerLeft F a.unit) n).app X ≫
        (NatTrans.rightDerived (whiskerLeft (F ⋙ (Lr ⋙ Lg)) ρ.hom) n).app X =
      (NatTrans.rightDerived (whiskerLeft F b.unit) n).app X ≫
        (NatTrans.rightDerived (whiskerLeft F (whiskerRight θ.hom (Rs ⋙ Rf))) n).app X := by
  have hu : whiskerLeft F a.unit ≫ whiskerLeft (F ⋙ (Lr ⋙ Lg)) ρ.hom =
      whiskerLeft F b.unit ≫ whiskerLeft F (whiskerRight θ.hom (Rs ⋙ Rf)) := by
    apply NatTrans.ext
    funext Y
    exact extendScalarsSquareIso_unit f r g s h (F.obj Y)
  simpa only [NatTrans.rightDerived_comp, NatTrans.comp_app] using
    congrArg (fun α => (NatTrans.rightDerived α n).app X) hu

/-- Ordinary right derivation preserves the counit square with the original
composite counits, in every degree. -/
@[reassoc]
theorem rightDerived_scalar_square_counit (F : C ⥤ MS') [F.Additive] (n : ℕ) (X : C) :
    (NatTrans.rightDerived (whiskerLeft F (whiskerRight ρ.hom (Lf ⋙ Ls))) n).app X ≫
        (NatTrans.rightDerived (whiskerLeft F b.counit) n).app X =
      (NatTrans.rightDerived (whiskerLeft (F ⋙ (Rg ⋙ Rr)) θ.hom) n).app X ≫
        (NatTrans.rightDerived (whiskerLeft F a.counit) n).app X := by
  have hc : whiskerLeft F (whiskerRight ρ.hom (Lf ⋙ Ls)) ≫ whiskerLeft F b.counit =
      whiskerLeft (F ⋙ (Rg ⋙ Rr)) θ.hom ≫ whiskerLeft F a.counit := by
    apply NatTrans.ext
    funext Y
    exact extendScalarsSquareIso_counit f r g s h (F.obj Y)
  simpa only [NatTrans.rightDerived_comp, NatTrans.comp_app] using
    congrArg (fun α => (NatTrans.rightDerived α n).app X) hc

/-- The square transformation on degree-zero derived objects preserves the
original `toRightDerivedZero` maps of both successive extension functors. -/
@[reassoc]
theorem toRightDerivedZero_scalar_square (F : C ⥤ MR) [F.Additive] (X : C) :
    (F ⋙ (Lf ⋙ Ls)).toRightDerivedZero.app X ≫
        (NatTrans.rightDerived (whiskerLeft F θ.hom) 0).app X =
      θ.hom.app (F.obj X) ≫ (F ⋙ (Lr ⋙ Lg)).toRightDerivedZero.app X :=
  NatTrans.rightDerived_toRightDerivedZero (whiskerLeft F θ.hom) X

end DerivedUnits

section ExactSquare

variable [PreservesFiniteLimits Lf] [PreservesFiniteColimits Lf]
  [PreservesFiniteLimits Lr] [PreservesFiniteColimits Lr]
  [PreservesFiniteLimits Lg] [PreservesFiniteColimits Lg]
  [PreservesFiniteLimits Ls] [PreservesFiniteColimits Ls]
  {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]

/-- In every degree, the commuting coefficient square intertwines the two
successive exact-target comparisons on each path through the ring square. -/
@[reassoc]
theorem rightDerived_scalar_extension_square_compare (F : C ⥤ MR) [F.Additive]
    (n : ℕ) (X : C) :
    (NatTrans.rightDerived (whiskerLeft F θ.hom) n).app X ≫
        ((F ⋙ Lr).rightDerivedCompIso Lg n).hom.app X ≫
        Lg.map ((F.rightDerivedCompIso Lr n).hom.app X) =
      ((F ⋙ Lf).rightDerivedCompIso Ls n).hom.app X ≫
        Ls.map ((F.rightDerivedCompIso Lf n).hom.app X) ≫
        θ.hom.app ((F.rightDerived n).obj X) := by
  have hs := Functor.rightDerivedCompIso_hom_naturality_target_app F
    (Lf ⋙ Ls) (Lr ⋙ Lg) θ.hom n X
  rw [Functor.rightDerivedCompIso_comp_hom_app F Lr Lg n X,
    Functor.rightDerivedCompIso_comp_hom_app F Lf Ls n X] at hs
  exact hs

end ExactSquare

section LocalizationSquare

local instance : Algebra R S := f.toAlgebra
local instance : Algebra R R' := r.toAlgebra
local instance : Algebra R' S' := g.toAlgebra
local instance : Algebra S S' := s.toAlgebra

variable (Mf Mr : Submonoid R) (Mg : Submonoid R') (Ms : Submonoid S)
  [IsLocalization Mf S] [IsLocalization Mr R']
  [IsLocalization Mg S'] [IsLocalization Ms S']

local instance : PreservesFiniteLimits Lf :=
  (extendScalars_finiteExact_of_isLocalization f Mf).1
local instance : PreservesFiniteColimits Lf :=
  (extendScalars_finiteExact_of_isLocalization f Mf).2
local instance : PreservesFiniteLimits Lr :=
  (extendScalars_finiteExact_of_isLocalization r Mr).1
local instance : PreservesFiniteColimits Lr :=
  (extendScalars_finiteExact_of_isLocalization r Mr).2
local instance : PreservesFiniteLimits Lg :=
  (extendScalars_finiteExact_of_isLocalization g Mg).1
local instance : PreservesFiniteColimits Lg :=
  (extendScalars_finiteExact_of_isLocalization g Mg).2
local instance : PreservesFiniteLimits Ls :=
  (extendScalars_finiteExact_of_isLocalization s Ms).1
local instance : PreservesFiniteColimits Ls :=
  (extendScalars_finiteExact_of_isLocalization s Ms).2

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]

include Mf Mr Mg Ms

/-- A commuting square of coefficient localizations earns the two-path
derived comparison law on arbitrary module-valued coefficient functors. -/
@[reassoc]
theorem rightDerived_localization_square_compare (F : C ⥤ MR) [F.Additive]
    (n : ℕ) (X : C) :
    (NatTrans.rightDerived (whiskerLeft F θ.hom) n).app X ≫
        ((F ⋙ Lr).rightDerivedCompIso Lg n).hom.app X ≫
        Lg.map ((F.rightDerivedCompIso Lr n).hom.app X) =
      ((F ⋙ Lf).rightDerivedCompIso Ls n).hom.app X ≫
        Ls.map ((F.rightDerivedCompIso Lf n).hom.app X) ≫
        θ.hom.app ((F.rightDerived n).obj X) := by
  exact rightDerived_scalar_extension_square_compare f r g s h F n X

end LocalizationSquare

end ModuleCat
