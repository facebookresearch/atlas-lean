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
public import MathlibExt.Algebra.Homology.KoszulComplexLocalTor
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.Localization.Basic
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

namespace KoszulEulerLocalizationClients.LocalTorModThree

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private abbrev S := ZMod 3
private def quotient : ℤ →+* S := Int.castRingHom S
private def family (_ : Fin 1) : ℤ := 3
private def prime : Ideal S := ⊥

local instance : prime.IsPrime := by
  dsimp [prime]
  infer_instance

private theorem quotient_surjective : Function.Surjective quotient :=
  ZMod.intCast_surjective

private theorem source_prime : prime.comap quotient = Ideal.span {(3 : ℤ)} := by
  ext z
  change ((z : ℤ) : ZMod 3) = 0 ↔ z ∈ Ideal.span {(3 : ℤ)}
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Ideal.mem_span_singleton]

private theorem regular_family :
    RingTheory.Sequence.IsWeaklyRegular ℤ (List.ofFn family) := by
  have hlist : List.ofFn family = [(3 : ℤ)] := rfl
  rw [hlist, RingTheory.Sequence.isWeaklyRegular_singleton_iff]
  intro x y h
  change (3 : ℤ) * x = 3 * y at h
  exact mul_left_cancel₀ (by decide : (3 : ℤ) ≠ 0) h

private theorem image_zero : (fun i => quotient (family i)) = (0 : Fin 1 → S) := by
  funext i
  change (3 : ZMod 3) = 0
  exact ZMod.natCast_self 3

private theorem minimal_image_prime :
    prime ∈ (Ideal.span (Set.range fun i => quotient (family i))).minimalPrimes := by
  have hI : Ideal.span (Set.range fun i => quotient (family i)) = prime := by
    rw [image_zero]
    simp [prime]
  rw [hI, Ideal.minimalPrimes_eq_subsingleton_self]
  simp

private abbrev A := Localization.AtPrime prime
private abbrev L := Localization.AtPrime (prime.comap quotient)

local instance : Algebra L A :=
  KoszulComplex.localRegularCoefficientAlgebra ℤ S quotient prime

private theorem localizing_units : prime.primeCompl ≤ IsUnit.submonoid S := by
  intro s hs
  change IsUnit s
  apply isUnit_iff_ne_zero.mpr
  change s ∉ prime at hs
  simpa [prime] using hs

private def localizationEquiv : S ≃ₐ[S] A :=
  IsLocalization.atUnits (R := S) (M := prime.primeCompl) (S := A) localizing_units

private theorem local_algebraMap_surjective : Function.Surjective (algebraMap S A) := by
  intro x
  obtain ⟨s, hs⟩ := localizationEquiv.surjective x
  refine ⟨s, ?_⟩
  exact (localizationEquiv.commutes s).symm.trans hs

private theorem local_regular_module_length : Module.length A A = 1 := by
  have hrestrict : Module.length S A = Module.length A A :=
    Module.length_eq_of_surjective (R := A) (M := A) (S := S)
      local_algebraMap_surjective
  calc
    Module.length A A = Module.length S A := hrestrict.symm
    _ = Module.length S S := localizationEquiv.symm.toLinearEquiv.length_eq
    _ = 1 := Module.length_eq_one S S

private abbrev imageFamily :=
  AlgebraicGeometry.FiniteCorrespondenceIntersection.localizedDiagonalFamily S
    (fun i => quotient (family i)) prime

private theorem localized_image_zero : imageFamily = (0 : Fin 1 → A) := by
  funext i
  change algebraMap S A (quotient (family i)) = 0
  rw [show quotient (family i) = 0 from congrFun image_zero i, map_zero]

private theorem functional_zero : KoszulComplex.familyFunctional A imageFamily = 0 := by
  rw [localized_image_zero]
  ext v
  simp [KoszulComplex.familyFunctional]

private abbrev K := KoszulComplex.familyComplex A imageFamily

private theorem differential_zero (n : ℕ) :
    KoszulComplex.differential A (Fin 1 → A)
      (KoszulComplex.familyFunctional A imageFamily) n = 0 := by
  rw [functional_zero]
  apply exteriorPower.linearMap_ext
  intro v
  simp [KoszulComplex.differential_apply_ιMulti]

private theorem complex_d_zero (i j : ℕ) : K.d i j = 0 := by
  by_cases h : (ComplexShape.down ℕ).Rel i j
  · change j + 1 = i at h
    subst i
    change (KoszulComplex.complex A (Fin 1 → A)
      (KoszulComplex.familyFunctional A imageFamily)).d (j + 1) j = 0
    rw [KoszulComplex.complex_d_succ, differential_zero, ModuleCat.ofHom_zero]
  · exact K.shape i j h

private def termHomologyIso (j : ℕ) : K.X j ≅ K.homology j :=
  (ShortComplex.HomologyData.ofZeros (K.sc j)
    (by change K.d _ _ = 0; exact complex_d_zero _ _)
    (by change K.d _ _ = 0; exact complex_d_zero _ _)).left.homologyIso

private def oneCoordinate : (Fin 1 → A) ≃ₗ[A] A where
  toFun x := x 0
  invFun a := fun _ => a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  right_inv _ := rfl

private def homologyZeroIso : K.homology 0 ≅ ModuleCat.of A A :=
  (termHomologyIso 0).symm ≪≫ (exteriorPower.zeroEquiv A (Fin 1 → A)).toModuleIso

private def homologyOneIso : K.homology 1 ≅ ModuleCat.of A A :=
  (termHomologyIso 1).symm ≪≫
    ((exteriorPower.oneEquiv A (Fin 1 → A)).trans oneCoordinate).toModuleIso

private theorem homology_zero_length : Module.length A (K.homology 0) = 1 :=
  homologyZeroIso.toLinearEquiv.length_eq.trans local_regular_module_length

private theorem homology_one_length : Module.length A (K.homology 1) = 1 :=
  homologyOneIso.toLinearEquiv.length_eq.trans local_regular_module_length

private abbrev T (j : ℕ) : ModuleCat L :=
  KoszulComplex.localRegularFamilyTorObject ℤ S quotient family prime j

private theorem tor_zero_length : Module.length L (T 0) = 1 :=
  (KoszulComplex.localRegularFamilyTor_length_eq ℤ S quotient quotient_surjective
    family regular_family prime 0).trans homology_zero_length

private theorem tor_one_length : Module.length L (T 1) = 1 :=
  (KoszulComplex.localRegularFamilyTor_length_eq ℤ S quotient quotient_surjective
    family regular_family prime 1).trans homology_one_length

private theorem tor_one_nonzero : ¬ IsZero (T 1) := by
  intro h
  have hz : Module.length L (T 1) = 0 :=
    Module.length_eq_zero_iff.mpr (ModuleCat.isZero_iff_subsingleton.mp h)
  rw [tor_one_length] at hz
  exact one_ne_zero hz

private def localEuler : ℤ :=
  KoszulComplex.localRegularFamilyTorEuler ℤ S quotient quotient_surjective
    family regular_family prime minimal_image_prime

private theorem localEuler_zero : localEuler = 0 := by
  change (∑ j ∈ Finset.range (1 + 1), (-1 : ℤ) ^ j * (Module.length L (T j)).toNat) = 0
  simp [Finset.sum_range_succ, tor_zero_length, tor_one_length]

/-- The source localization is at the actual ideal generated by three. -/
example : prime.comap quotient = Ideal.span {(3 : ℤ)} := source_prime

/-- The image-family Koszul complex has two nonzero homology lengths. -/
example : Module.length A (K.homology 0) = 1 ∧ Module.length A (K.homology 1) = 1 :=
  ⟨homology_zero_length, homology_one_length⟩

/-- The public local Tor comparison retains both degree-zero and degree-one lengths. -/
example : Module.length L (T 0) = 1 ∧ Module.length L (T 1) = 1 :=
  ⟨tor_zero_length, tor_one_length⟩

/-- Degree-one local Tor is nonzero. -/
example : ¬ IsZero (T 1) := tor_one_nonzero

/-- The signed local Tor sum and the public Koszul Euler sum both vanish. -/
example : localEuler = 0 ∧
    AlgebraicGeometry.FiniteCorrespondenceIntersection.localizedDiagonalKoszulEuler S
      (fun i => quotient (family i)) prime minimal_image_prime = 0 := by
  exact ⟨localEuler_zero,
    (KoszulComplex.localRegularFamilyTorEuler_eq_localizedDiagonalKoszulEuler
      ℤ S quotient quotient_surjective family regular_family prime minimal_image_prime).symm.trans
      localEuler_zero⟩

/-- The local regular-family Tor vanishes above the rank-one source complex. -/
example (j : ℕ) (hj : 1 < j) : IsZero (T j) :=
  KoszulComplex.localRegularFamilyTor_isZero_above ℤ S quotient family regular_family
    prime j hj

end KoszulEulerLocalizationClients.LocalTorModThree

end
