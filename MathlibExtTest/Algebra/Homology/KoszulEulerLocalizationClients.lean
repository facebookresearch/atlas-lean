/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Module.DirectLimitAway
public import MathlibExt.Algebra.Homology.ElementEuler
public import MathlibExt.Algebra.Homology.KoszulComplexProjectiveLift
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Length
public import Mathlib.Data.ZMod.Basic

/-!
# Localization, Euler characteristic and a nonflat Koszul target

The integer module `ULift.{1} (ZMod 6)` is finite and nonflat. Away from `2`, its independently
formed stage-one unit and fraction `1/2` have detector value `2` modulo `3`, while the raw
nonzero element `3` dies. Multiplication by the nonzero integer `6` is zero on this finite
module, giving Euler characteristic zero from native finite-length data.

A rank-one family with coefficient `6` has a quotient map given by multiplication by `2`
modulo `6`. Its actual lift to a native projective resolution has augmentation value `2` on
the degree-zero exterior unit. The family index and coefficient carrier occupy universe one;
the ring remains in universe zero.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped BigOperators

namespace KoszulEulerLocalizationClients

private abbrev M := ULift.{1} (ZMod 6)
private abbrev D := ULift.{1} (ZMod 3)
private def m₁ : M := ULift.up 1
private def m₃ : M := ULift.up 3
private def d₂ : D := ULift.up 2
private abbrev powers := Submonoid.powers (2 : ℤ)
private abbrev L := Module.AwayDirectLimit M (2 : ℤ)
private abbrev LM := LocalizedModule.Away (2 : ℤ) M

local instance : Module ℤ (Module.AwayDirectLimit (ULift.{1} (ZMod 6)) (2 : ℤ)) :=
  Module.DirectLimit.module (R := ℤ) (G := fun _ : ℕ => ULift.{1} (ZMod 6))
    (f := Module.awayTransition (ULift.{1} (ZMod 6)) (2 : ℤ))

local instance : Module ℤ (LocalizedModule.Away (2 : ℤ) (ULift.{1} (ZMod 6))) :=
  OreLocalization.instModuleOfIsScalarTower (R₀ := ℤ) (R := ℤ)
    (X := ULift.{1} (ZMod 6)) (S := Submonoid.powers (2 : ℤ))
private def stage (n : ℕ) : M →ₗ[ℤ] L :=
  Module.DirectLimit.of ℤ ℕ (fun _ => M) (Module.awayTransition M (2 : ℤ)) n
private def denominator : powers := ⟨2, ⟨1, by simp⟩⟩
private def fraction : LM := LocalizedModule.mk m₁ denominator
private abbrev e := Module.awayDirectLimitLinearEquiv M (2 : ℤ)

private def reduceThree : M →ₗ[ℤ] D :=
  (ULift.moduleEquiv : D ≃ₗ[ℤ] ZMod 3).symm.toLinearMap.comp
    (((ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3)).toAddMonoidHom.toIntLinearMap).comp
      (ULift.moduleEquiv : M ≃ₗ[ℤ] ZMod 6).toLinearMap)
private lemma double_squared (x : D) : (2 : ℤ) • ((2 : ℤ) • x) = x := by
  apply ULift.ext
  change (2 : ℤ) • ((2 : ℤ) • x.down) = x.down
  rw [smul_smul]
  change (4 : ℤ) • x.down = x.down
  rw [zsmul_eq_mul, show ((4 : ℤ) : ZMod 3) = 1 by decide, one_mul]
private lemma two_unit : IsUnit (algebraMap ℤ (Module.End ℤ D) (2 : ℤ)) := by
  rw [Module.End.isUnit_iff]
  change Function.Bijective (fun x : D => (2 : ℤ) • x)
  constructor
  · intro x y h
    have hh := congrArg (fun z : D => (2 : ℤ) • z) h
    simpa only [double_squared] using hh
  · intro x
    exact ⟨(2 : ℤ) • x, double_squared x⟩
private lemma units (s : powers) : IsUnit (algebraMap ℤ (Module.End ℤ D) s) := by
  rcases s with ⟨s, n, rfl⟩
  simpa only [map_pow] using two_unit.pow n
private def fractionDetector : LM →ₗ[ℤ] D := LocalizedModule.lift powers reduceThree units
private def limitDetector : L →ₗ[ℤ] D := fractionDetector.comp e.toLinearMap

private lemma fraction_value : fractionDetector fraction = d₂ := by
  erw [fractionDetector, fraction,
    LocalizedModule.lift_mk (S := powers) reduceThree units m₁ denominator,
    Module.End.algebraMap_isUnit_inv_apply_eq_iff]
  apply ULift.ext
  change (1 : ZMod 3) = (2 : ℤ) • (2 : ZMod 3)
  decide
private lemma forward_value : e (stage 1 m₁) = fraction := by
  simpa only [e, stage, fraction, denominator, pow_one] using!
    Module.awayDirectLimitLinearEquiv_of M (2 : ℤ) 1 m₁
private lemma d₂_ne_zero : d₂ ≠ 0 := by
  intro h
  have hh := congrArg ULift.down h
  exact (by decide : (2 : ZMod 3) ≠ 0) hh
private lemma m₃_ne_zero : m₃ ≠ 0 := by
  intro h
  have hh := congrArg ULift.down h
  exact (by decide : (3 : ZMod 6) ≠ 0) hh
private lemma killed_three : stage 0 m₃ = 0 := by
  have ht := Module.DirectLimit.of_f (R := ℤ) (G := fun _ : ℕ => M)
    (f := Module.awayTransition M (2 : ℤ)) (i := 0) (j := 1)
    (hij := Nat.zero_le 1) (x := m₃)
  change stage 1 (Module.awayTransition M (2 : ℤ) 0 1 (Nat.zero_le 1) m₃) = stage 0 m₃ at ht
  have hmul : Module.awayTransition M (2 : ℤ) 0 1 (Nat.zero_le 1) m₃ = 0 := by
    change (2 : ℤ) • m₃ = 0
    apply ULift.ext
    decide
  exact ht.symm.trans ((congrArg (stage 1) hmul).trans (stage 1).map_zero)

private lemma six_smul (x : M) : (6 : ℤ) • x = 0 := by
  apply ULift.ext
  change (6 : ℤ) • x.down = 0
  rw [zsmul_eq_mul, show ((6 : ℤ) : ZMod 6) = 0 by decide, zero_mul]
private lemma six_operator : LinearMap.lsmul ℤ M (6 : ℤ) = 0 := by
  apply LinearMap.ext
  intro x
  exact six_smul x
private lemma finite_length : Module.length ℤ M ≠ ⊤ := by
  let : IsArtinian ℤ M := isArtinian_of_finite (R := ℤ) (M := M)
  exact Module.length_ne_top (R := ℤ) (M := M)
private theorem eulerData : Module.ElementEulerFiniteLength ℤ M 6 :=
  Module.ElementEulerFiniteLength.of_module_length ℤ M 6 finite_length

private abbrev I := ULift.{1} Unit
private def family (_ : I) : ℤ := 6
private abbrev J := KoszulComplex.ideal ℤ (I → ℤ) (KoszulComplex.familyFunctional ℤ family)
private abbrev Z : ModuleCat.{1} ℤ := ModuleCat.of ℤ M
private def integerToM : ℤ →ₗ[ℤ] M :=
  (ULift.moduleEquiv : M ≃ₗ[ℤ] ZMod 6).symm.toLinearMap.comp
    (Int.castAddHom (ZMod 6)).toIntLinearMap
private def quotientMapBase : ℤ →ₗ[ℤ] M := (2 : ℤ) • integerToM
private lemma quotientMapBase_six : quotientMapBase 6 = 0 := by
  apply ULift.ext
  change (2 : ℤ) • (6 : ZMod 6) = 0
  decide
private lemma ideal_killed : J ≤ LinearMap.ker quotientMapBase := by
  dsimp only [J]
  rw [KoszulComplex.familyIdeal_eq_span]
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  apply LinearMap.mem_ker.mpr
  change quotientMapBase 6 = 0
  exact quotientMapBase_six
private def quotientMap : KoszulComplex.familyAugmentationTarget ℤ family ⟶ Z :=
  ModuleCat.ofHom ((J.liftQ quotientMapBase ideal_killed).comp
    (ULift.moduleEquiv : ULift.{1} (ℤ ⧸ J) ≃ₗ[ℤ] (ℤ ⧸ J)).toLinearMap)
private def resolution : ProjectiveResolution Z := projectiveResolution Z
private abbrev familyLift :=
  KoszulComplex.familyLiftToProjectiveResolution ℤ family quotientMap resolution
private def exteriorUnit : (KoszulComplex.familyComplex ℤ family).X 0 := by
  change ⋀[ℤ]^0 (I → ℤ)
  exact exteriorPower.ιMulti ℤ 0 (fun i => Fin.elim0 i)
private lemma quotientMapBase_one : quotientMapBase 1 = (ULift.up 2 : M) := rfl
private lemma lifted_unit_value :
    (resolution.π.f 0).hom ((familyLift.f 0).hom exteriorUnit) = (ULift.up 2 : M) := by
  have h := congrArg (fun f : (KoszulComplex.familyComplex ℤ family).X 0 ⟶ Z =>
    f.hom exteriorUnit)
    (KoszulComplex.familyLiftToProjectiveResolution_f_zero_comp
      ℤ family quotientMap resolution)
  change (resolution.π.f 0).hom ((familyLift.f 0).hom exteriorUnit) =
    quotientMap.hom
      (((KoszulComplex.augmentation ℤ (I → ℤ)
        (KoszulComplex.familyFunctional ℤ family)).f 0).hom exteriorUnit) at h
  erw [h, KoszulComplex.augmentation_f_zero_apply,
    KoszulComplex.augmentationLinearLifted_apply]
  change quotientMap.hom (ULift.up (KoszulComplex.augmentationLinear ℤ (I → ℤ)
    (KoszulComplex.familyFunctional ℤ family)
      (exteriorPower.ιMulti ℤ 0 (fun i => Fin.elim0 i)))) = (ULift.up 2 : M)
  rw [KoszulComplex.augmentationLinear_apply_ιMulti]
  change (J.liftQ quotientMapBase ideal_killed) (J.mkQ 1) = (ULift.up 2 : M)
  exact (J.liftQ_apply quotientMapBase (h := ideal_killed) 1).trans quotientMapBase_one

/-- A stage-one unit maps to the independently formed fraction one over two. -/
example : e (stage 1 m₁) = fraction := forward_value

/-- The inverse comparison recovers that independently formed stage-one representative. -/
example : e.symm fraction = stage 1 m₁ := by
  apply e.injective
  rw [e.apply_symm_apply, forward_value]

/-- Both localization models have a nonzero unit detector value two modulo three. -/
example : limitDetector (stage 1 m₁) = d₂ ∧ stage 1 m₁ ≠ 0 ∧ fraction ≠ 0 := by
  have hv : limitDetector (stage 1 m₁) = d₂ := by
    dsimp only [limitDetector]
    change fractionDetector (e (stage 1 m₁)) = d₂
    rw [forward_value, fraction_value]
  refine ⟨hv, ?_, ?_⟩
  · intro h
    exact d₂_ne_zero (hv.symm.trans ((congrArg limitDetector h).trans limitDetector.map_zero))
  · intro h
    exact d₂_ne_zero
      (fraction_value.symm.trans ((congrArg fractionDetector h).trans fractionDetector.map_zero))

/-- The nonzero raw element three is killed by the actual successor transition. -/
example : m₃ ≠ 0 ∧ stage 0 m₃ = 0 := ⟨m₃_ne_zero, killed_three⟩

/-- Multiplication clears the stage of the actual nonzero direct-limit unit. -/
example : (2 : ℤ) • stage 1 m₁ = stage 0 m₁ := by
  simpa only [L, stage, pow_one, Module.awayDirectLimitMap] using!
    Module.pow_smul_of_eq_awayDirectLimitMap M (2 : ℤ) 1 m₁

/-- The torsion coefficient is genuinely nonflat over the integer ring. -/
example : ¬Module.Flat ℤ M := by
  intro hflat
  let := hflat
  have hr : IsRegular (6 : ℤ) := IsRegular.of_ne_zero (by decide : (6 : ℤ) ≠ 0)
  have hz : (6 : ℤ) • m₁ = (6 : ℤ) • (0 : M) :=
    (six_smul m₁).trans ((smul_zero (6 : ℤ)).symm)
  have hh := (Module.Flat.isSMulRegular_of_isRegular (M := M) hr) hz
  have hv := congrArg ULift.down hh
  exact (by decide : (1 : ZMod 6) ≠ 0) hv

/-- A nonzero integer acting by zero has Euler characteristic zero on the finite module. -/
example : (6 : ℤ) ≠ 0 ∧ Module.elementEulerCharacteristic ℤ M 6 eulerData = 0 :=
  ⟨by decide, Module.elementEulerCharacteristic_eq_zero_of_lsmul_eq_zero
    ℤ M 6 six_operator eulerData⟩

/-- The actual family lift has nonzero augmentation value two on the exterior unit. -/
example : (resolution.π.f 0).hom ((familyLift.f 0).hom exteriorUnit) = (ULift.up 2 : M) ∧
    (familyLift.f 0).hom exteriorUnit ≠ 0 := by
  refine ⟨lifted_unit_value, ?_⟩
  intro h
  have hv := lifted_unit_value
  rw [h, map_zero] at hv
  have hh := congrArg ULift.down hv
  exact (by decide : (0 : ZMod 6) ≠ 2) hh

/-- The rank-one lift also satisfies the full augmentation square. -/
example : familyLift ≫ resolution.π =
    KoszulComplex.augmentation ℤ (I → ℤ) (KoszulComplex.familyFunctional ℤ family) ≫
      (ChainComplex.single₀ (ModuleCat.{1} ℤ)).map quotientMap :=
  KoszulComplex.familyLiftToProjectiveResolution_commutes ℤ family quotientMap resolution

end KoszulEulerLocalizationClients

end
