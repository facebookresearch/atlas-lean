/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import MathlibExt.Algebra.Category.ModuleCat.ScalarExtensionSquareRightDerived
public import MathlibExtTest.Algebra.Category.ModuleCat.MixedSixTwoStageLocalization
public meta import Mathlib.Tactic.NormNum

/-!
# Direct and successive coefficient localizations on six-torsion

The coefficient square compares direct extension from ℤ to ℤ[1/3,1/2] with
extension first at three and then at two. Its adjunction mate transports the
actual composite unit to the direct unit.

The unit class of 1 in the free integer module remains nonzero through this
square, with rational reader 1. The same square kills ℤ/6 after its first unit
retains 1. The ordinary degree-zero class uses the original derived unit and
has the same nonzero reader.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.MixedSixScalarSquare

open ThreeLocalizationDerivedCoefficients ThreeLocalizationUnitAndBoundary
open MixedSixTwoStageLocalization

local notation "f" => algebraMap ℤ A
local notation "s" => algebraMap A B
local notation "d" => s.comp f
local notation "I" => (ModuleCat.extendScalars (RingHom.id ℤ) : C ⥤ C)
local notation "D" => (ModuleCat.extendScalars d : C ⥤ ModuleCat.{0} B)
local notation "RD" => (ModuleCat.restrictScalars d : ModuleCat.{0} B ⥤ C)
local notation "adD" => ModuleCat.extendRestrictScalarsAdj d
local notation "adI" => ModuleCat.extendRestrictScalarsAdj (RingHom.id ℤ)
local notation "eI" => ModuleCat.extendScalarsId ℤ
local notation "h" => (show d.comp (RingHom.id ℤ) = s.comp f by ext z; rfl)
local notation "θ" => ModuleCat.extendScalarsSquareIso f (RingHom.id ℤ) d s h

local instance : PreservesFiniteLimits I := preservesFiniteLimits_of_natIso eI.symm
local instance : PreservesFiniteColimits I := preservesFiniteColimits_of_natIso eI.symm
local instance : PreservesFiniteLimits D :=
  preservesFiniteLimits_of_natIso (ModuleCat.extendScalarsComp f s).symm
local instance : PreservesFiniteColimits D :=
  preservesFiniteColimits_of_natIso (ModuleCat.extendScalarsComp f s).symm

/-- The first coefficient localization embeds in the rationals by its universal map. -/
def rationalA : A →+* ℚ := IsLocalization.lift (M := S) (S := A)
    (g := algebraMap ℤ ℚ) (by
  intro t
  rcases t.property with ⟨n, hn⟩
  change IsUnit ((t.val : ℤ) : ℚ)
  rw [← hn, Int.cast_pow]
  exact (by norm_num : IsUnit (3 : ℚ)).pow n)

/-- The second coefficient localization also has a rational universal map. -/
def rationalB : B →+* ℚ := IsLocalization.lift (M := S₂) (S := B) (g := rationalA) (by
  intro t
  rcases t.property with ⟨n, hn⟩
  rw [← hn, map_pow]
  exact (by simpa only [map_ofNat] using (by norm_num : IsUnit (2 : ℚ))).pow n)

/-- The final coefficient ring is nontrivial, detected by the rational map. -/
theorem one_B_ne_zero : (1 : B) ≠ 0 := by
  intro hz
  have hq := congrArg rationalB hz
  rw [map_one, map_zero] at hq
  exact one_ne_zero hq

/-- The square mate sends every successive native unit to the direct unit,
after the native identity-extension isomorphism. -/
theorem square_unit (N : C) (x : N) :
    D.map (eI.hom.app N) (θ.hom.app N ((adj.comp adj₂).unit.app N x)) =
      adD.unit.app N x := by
  have hu := ModuleCat.extendScalarsSquareIso_unit f (RingHom.id ℤ) d s h N
  have hx := congrArg (fun k => k x) hu
  have ht : θ.hom.app N ((adj.comp adj₂).unit.app N x) =
      adD.unit.app (I.obj N) (adI.unit.app N x) := hx.symm
  have hn := congrArg (fun k => k (adI.unit.app N x))
    (adD.unit.naturality (eI.hom.app N))
  have hi : eI.hom.app N (adI.unit.app N x) = x := by
    simpa only [ModuleCat.extendRestrictScalarsAdj_unit_app_apply] using
      ModuleCat.extendScalarsId_hom_app_one_tmul N x
  calc
    _ = D.map (eI.hom.app N) (adD.unit.app (I.obj N) (adI.unit.app N x)) := by rw [ht]
    _ = adD.unit.app N (eI.hom.app N (adI.unit.app N x)) := hn.symm
    _ = _ := by rw [hi]

/-- The final ring as a coefficient module over itself. -/
abbrev finalModule : ModuleCat.{0} B := ModuleCat.of B B

/-- The original integer coefficient map into the final ring. -/
def integerCoefficient : integers ⟶ RD.obj finalModule :=
  (forget₂ C AddCommGrpCat.{0}).preimage
    (AddCommGrpCat.ofHom (algebraMap ℤ B).toAddMonoidHom)

/-- The direct tensor reader is earned from the native extension/restriction adjunction. -/
def directReader : D.obj integers ⟶ finalModule :=
  (adD.homEquiv integers finalModule).symm integerCoefficient

/-- The direct reader evaluates the original direct unit as the integer coefficient map. -/
theorem directReader_unit (z : ℤ) :
    directReader (adD.unit.app integers z) = algebraMap ℤ B z := by
  have he : adD.homEquiv integers finalModule directReader = integerCoefficient :=
    (adD.homEquiv integers finalModule).apply_symm_apply integerCoefficient
  have hc : integerCoefficient z = algebraMap ℤ B z :=
    congrArg (fun k : (forget₂ C AddCommGrpCat.{0}).obj integers ⟶
        (forget₂ C AddCommGrpCat.{0}).obj (RD.obj finalModule) => k z)
      ((forget₂ C AddCommGrpCat.{0}).map_preimage
        (AddCommGrpCat.ofHom (algebraMap ℤ B).toAddMonoidHom))
  exact (congrArg (fun k => k z) he).trans hc

/-- The forward coefficient-square reader, formed before decoding a unit class. -/
def squareReader : (L ⋙ H).obj integers ⟶ finalModule :=
  θ.hom.app integers ≫ D.map (eI.hom.app integers) ≫ directReader

/-- The actual successive unit class of 1 in the free integer module. -/
def squareClass : (L ⋙ H).obj integers := (adj.comp adj₂).unit.app integers (1 : ℤ)

/-- The forward square reader sends the original free unit class to 1. -/
theorem squareReader_class : squareReader squareClass = 1 := by
  change directReader (D.map (eI.hom.app integers)
    (θ.hom.app integers ((adj.comp adj₂).unit.app integers (1 : ℤ)))) = 1
  rw [square_unit, directReader_unit, map_one]

/-- The original free unit class remains nonzero before the forward reader. -/
theorem squareClass_ne_zero : squareClass ≠ 0 := by
  intro hz
  have hr := squareReader_class
  rw [hz, map_zero] at hr
  exact one_B_ne_zero hr.symm

local notation "P" => F ⋙ (L ⋙ H)
local notation "Q" => F ⋙ (I ⋙ D)

/-- The same raw free class under the original ordinary degree-zero unit. -/
def derivedSquareClass : (P.rightDerived 0).obj integers :=
  P.toRightDerivedZero.app integers squareClass

/-- The degree-zero reader uses the derived square coefficient map and the
canonical direct degree-zero normalization. -/
def derivedSquareReader : (P.rightDerived 0).obj integers ⟶ finalModule :=
  (NatTrans.rightDerived (whiskerLeft F θ.hom) 0).app integers ≫
    Q.rightDerivedZeroIsoSelf.hom.app integers ≫ D.map (eI.hom.app integers) ≫ directReader

/-- The derived reader preserves the original unit before the forward square reader. -/
@[reassoc]
theorem derivedSquareReader_unit :
    P.toRightDerivedZero.app integers ≫ derivedSquareReader = squareReader := by
  have hz := ModuleCat.toRightDerivedZero_scalar_square f (RingHom.id ℤ) d s h F integers
  have hr := congrArg (fun k => k ≫ Q.rightDerivedZeroIsoSelf.hom.app integers ≫
    D.map (eI.hom.app integers) ≫ directReader) hz
  simpa only [derivedSquareReader, squareReader, Category.assoc,
    Functor.rightDerivedZeroIsoSelf_inv_hom_id_app_assoc] using hr

/-- The ordinary derived class has the same reader 1 as the raw coefficient-square class. -/
theorem derivedSquareReader_class : derivedSquareReader derivedSquareClass = 1 := by
  have hr := congrArg (fun k => k squareClass) derivedSquareReader_unit
  exact hr.trans squareReader_class

/-- The original ordinary degree-zero class remains nonzero. -/
theorem derivedSquareClass_ne_zero : derivedSquareClass ≠ 0 := by
  intro hz
  have hr := derivedSquareReader_class
  rw [hz, map_zero] at hr
  exact one_B_ne_zero hr.symm

/-- The same square kills six-torsion after its first localization unit retains 1. -/
theorem mixed_first_nonzero_square_zero :
    firstUnit (1 : ZMod 6) ≠ 0 ∧ (adj.comp adj₂).unit.app mixed (1 : ZMod 6) = 0 := by
  refine ⟨firstUnit_one_ne_zero, ?_⟩
  exact ((ModuleCat.isZero_iff_subsingleton (H.obj (L.obj mixed))).mp
    second_target_isZero).elim _ _

/-- Multiplication by three is not invertible on the original six-torsion input. -/
theorem mixed_three_not_isIso : ¬ IsIso ((3 : ℕ) • (𝟙 mixed)) := by
  intro hi
  letI := hi
  have hm := (ModuleCat.mono_iff_injective ((3 : ℕ) • (𝟙 mixed))).mp inferInstance
  exact (by decide : (2 : ZMod 6) ≠ 0) (hm (by
    change (3 : ℕ) • (2 : ZMod 6) = (3 : ℕ) • (0 : ZMod 6)
    norm_num [nsmul_eq_mul]))

end MathlibExtTest.MixedSixScalarSquare
