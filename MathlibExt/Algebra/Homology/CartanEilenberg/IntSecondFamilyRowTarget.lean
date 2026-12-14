/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitHomologyTargetComposition
public import MathlibExt.Algebra.Homology.HomologicalComplexTargetUnop
public import MathlibExt.Algebra.Homology.CartanEilenberg.IntSecondFamilyTargetComparison

/-!
# The actual native target comparison preserves the stored CE row complex

Restriction of the original unop horizontal-homology comparison gives an
isomorphism of the nonnegative resolution rows. The exact-target composition
law for the same original split row identifies its components with the stored
CE coefficient-homology charts. Mapping the same stored homology-resolution
complex isomorphism then gives the cochain square with the original native
injective resolution. No new resolution or preservation of injectives by the
target functor occurs.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

attribute [local instance] preservesFiniteLimits_op preservesFiniteColimits_op

universe uC vC uD vD uE vE

namespace CochainComplex.InjectiveCartanEilenbergResolutionInt

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {A : CochainComplex C ℤ} (Q : InjectiveCartanEilenbergResolutionInt A)
  (F : C ⥤ D) [F.Additive]
  (H : D ⥤ E) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]

local notation "M" => F.op.mapBicomplexInt Q.bicomplex
local notation "HC" => H.mapHomologicalComplex (.up ℕ)
local notation "e" => ComplexShape.embeddingUpNat
local notation "χ" => Functor.mapHomologicalComplexCompIso (F := F) (G := H)
  (Iso.refl (F ⋙ H)) (.up ℕ)

/-- Restriction of the original unop target comparison retains the actual
nonnegative horizontal-homology row and all its differentials. -/
def secondFamilyNatRowTargetIso (q : ℤ) :
    HC.obj (Q.secondFamilyNatHomologyRow F q) ≅ Q.secondFamilyNatHomologyRow (F ⋙ H) q :=
  mapRestrictionIso (M.dualResolutionHorizontalHomologyComplex q) H e ≪≫
    (e.restrictionFunctor E).mapIso (mapUnopHorizontalHomologyIso M H q)

/-- Every component is the original exact-target homology comparison
of the same mapped split horizontal row, in the original integer degree. -/
@[simp]
theorem secondFamilyNatRowTargetIso_hom_f (q : ℤ) (r : ℕ) :
    (Q.secondFamilyNatRowTargetIso F H q).hom.f r =
      ((((M.flip.X (r : ℤ)).sc q).mapHomologyIso H.op).hom).unop := by
  dsimp only [secondFamilyNatRowTargetIso, Iso.trans_hom, Functor.mapIso_hom]
  change (𝟙 _) ≫ (mapUnopHorizontalHomologyIso M H q).hom.f (r : ℤ) = _
  rw [Category.id_comp, mapUnopHorizontalHomologyIso_hom_f]

/-- The actual row target map preserves the coefficient-homology chart
earned from the same original CE splitting, before any derived computation. -/
@[reassoc]
theorem secondFamilyNatRowTargetIso_coefficient (q : ℤ) :
    (Q.secondFamilyNatRowTargetIso F H q).hom ≫
        (Q.secondFamilyNatCoefficientRowIso (F ⋙ H) q).hom =
      HC.map (Q.secondFamilyNatCoefficientRowIso F q).hom ≫
        (χ.app (hHomologyCx Q.bicomplex q).unop).hom := by
  apply HomologicalComplex.hom_ext
  intro r
  simp only [HomologicalComplex.comp_f, secondFamilyNatRowTargetIso_hom_f]
  change ((((M.flip.X (r : ℤ)).sc q).mapHomologyIso H.op).hom).unop ≫
      (Q.rowMainCoefficientHomologyIso (F ⋙ H).op (r : ℤ) q).inv.unop =
    H.map (Q.rowMainCoefficientHomologyIso F.op (r : ℤ) q).inv.unop ≫ 𝟙 _
  rw [Category.comp_id]
  have h := (Q.rowMainSplitting (r : ℤ)).mapHomologyIso_comp_inv F.op H.op q
  simpa only [CategoryTheory.unop_comp, Functor.op_map, Quiver.Hom.unop_op,
    CategoryTheory.CartanEilenbergResolutionInt.rowMainCoefficientHomologyIso] using
      congrArg Quiver.Hom.unop h

/-- The same original stored homology-resolution complex isomorphism
makes the target row comparison commute with its native injective-resolution chart. -/
@[reassoc]
theorem secondFamilyNatRowTargetIso_injective (q : ℤ) :
    (Q.secondFamilyNatRowTargetIso F H q).hom ≫
        (Q.secondFamilyNatRowInjectiveIso (F ⋙ H) q).hom =
      HC.map (Q.secondFamilyNatRowInjectiveIso F q).hom ≫
        (χ.app (Q.homologyInjectiveResolution q).cocomplex).hom := by
  dsimp only [secondFamilyNatRowInjectiveIso, Iso.trans_hom, Functor.mapIso_hom]
  simp only [Functor.map_comp, Category.assoc]
  rw [secondFamilyNatRowTargetIso_coefficient_assoc Q F H q,
    ← χ.hom.naturality (Q.homologyResolutionUnopComplexIso q).hom]

end CochainComplex.InjectiveCartanEilenbergResolutionInt
