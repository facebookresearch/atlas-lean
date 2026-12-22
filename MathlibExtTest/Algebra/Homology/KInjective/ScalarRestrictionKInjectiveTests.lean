/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.KInjective.RightAdjointCriterion
public import MathlibExt.Algebra.Homology.MapAdjunction
public import MathlibExt.Algebra.Category.ModuleCat.CochainKIChangeOfRings
public import MathlibExt.Algebra.Category.ModuleCat.IntegerTorsionKIObstruction
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Injective
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Exact and nonexact scalar restrictions on native KI single complexes

The integral short exact sequence Z --×3→ Z --mod3→ ZMod3 defines the
actual acyclic integer cochain complex in degrees 0,1,2. Its reduction
map to the single complex on ZMod3 in degree zero is not nullhomotopic:
the original (1,0) homotopy component would extend reduction across ×3,
and evaluation at one would give 0=1 in ZMod3.

The same object is injective over the field ZMod3. Thus its single
complex is KI before restriction and is not KI after restriction to Z.
Restriction itself is exact and right adjoint; its scalar-extension left
adjoint fails to preserve finite limits.

For Q→Q[X], injectivity over the field Q earns exactness of the actual
scalar-extension left adjoint. Polynomial coinduction of Q is injective
and KI over Q[X], and restriction is KI over Q. Its literal coefficient-zero
functional is nonzero, is killed by X, and its actual coefficient-doubling
map is detected at one. No desired value or map is a fixture premise.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace MathlibExtTest.KInjectiveScalarRestriction

private theorem field_object_injective {k : Type*} [DivisionRing k] (M : ModuleCat.{0} k) :
    CategoryTheory.Injective M := by
  refine ⟨?_⟩
  intro X Y g f hf
  have hker : LinearMap.ker f.hom = ⊥ :=
    LinearMap.ker_eq_bot.mpr ((ModuleCat.mono_iff_injective f).mp hf)
  refine ⟨ModuleCat.ofHom (g.hom.comp f.hom.leftInverse), ?_⟩
  ext x
  change g.hom (f.hom.leftInverse (f.hom x)) = g.hom x
  rw [LinearMap.leftInverse_apply_of_inj hker]

abbrev IntModule := ModuleCat.of ℤ ℤ
abbrev ThreeField := ModuleCat.of (ZMod 3) (ZMod 3)
def intToThree : ℤ →+* ZMod 3 := Int.castRingHom (ZMod 3)
abbrev RestrictThree := ModuleCat.restrictScalars intToThree
abbrev ThreeModule := RestrictThree.obj ThreeField

/-- The original ground monomorphism is multiplication by three. -/
def multiplyThree : IntModule ⟶ IntModule :=
  ModuleCat.ofHom ((3 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))

/-- Reduction has the actual restricted field carrier and coefficient action. -/
def reduceThree : IntModule ⟶ ThreeModule := ModuleCat.ofHom
  { toFun := fun n => (n : ZMod 3)
    map_add' := Int.cast_add
    map_smul' := fun r n => by
      change ((r * n : ℤ) : ZMod 3) = (r : ZMod 3) * (n : ZMod 3)
      exact Int.cast_mul r n }

@[simp] theorem multiplyThree_apply (n : ℤ) : multiplyThree.hom n = 3 * n := rfl
@[simp] theorem reduceThree_apply (n : ℤ) : reduceThree.hom n = (n : ZMod 3) := rfl

def integralSequence : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk multiplyThree reduceThree (by
    ext n
    change ((3 * n : ℤ) : ZMod 3) = 0
    simp only [Int.cast_mul]
    norm_num)

theorem integralSequence_shortExact : integralSequence.ShortExact := by
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · apply integralSequence.moduleCat_exact_iff.mpr
    intro n hn
    have hd : (3 : ℤ) ∣ n := (ZMod.intCast_zmod_eq_zero_iff_dvd n 3).mp hn
    obtain ⟨a, ha⟩ := hd
    exact ⟨a, ha.symm⟩
  · apply (ModuleCat.mono_iff_injective multiplyThree).mpr
    intro a b h
    exact mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0) h
  · exact (ModuleCat.epi_iff_surjective reduceThree).mpr (ZMod.intCast_surjective)

abbrev IntegralAcyclic := integralSequence.cochainTestComplex
abbrev SingleThree := (HomologicalComplex.single (ModuleCat.{0} ℤ) (.up ℤ) 0).obj ThreeModule
abbrev FieldSingleThree := (HomologicalComplex.single (ModuleCat.{0} (ZMod 3)) (.up ℤ) 0).obj ThreeField
def originalReductionMap : IntegralAcyclic ⟶ SingleThree :=
  integralSequence.cochainTestToSingle reduceThree

theorem no_extension_of_reduction : ¬ ∃ s : IntModule ⟶ ThreeModule, multiplyThree ≫ s = reduceThree := by
  rintro ⟨s, hs⟩
  have he := congrArg (fun f : IntModule ⟶ ThreeModule => f.hom) hs
  have h1 := DFunLike.congr_fun he (1 : ℤ)
  change s.hom (3 : ℤ) = (1 : ZMod 3) at h1
  have h3 : s.hom (3 : ℤ) = (3 : ZMod 3) * s.hom (1 : ℤ) := by
    have h := s.hom.map_smul (3 : ℤ) (1 : ℤ)
    rw [show (3 : ℤ) • (1 : ℤ) = (3 : ℤ) by norm_num] at h
    change s.hom (3 : ℤ) = intToThree (3 : ℤ) * s.hom (1 : ℤ) at h
    exact h
  have hzero : s.hom (3 : ℤ) = 0 := by rw [h3]; norm_num
  have hbad : (0 : ZMod 3) = 1 := hzero.symm.trans h1
  exact zero_ne_one hbad

theorem originalReductionMap_not_nullhomotopic : ¬ Nonempty (Homotopy originalReductionMap 0) :=
  integralSequence.cochainTestToSingle_not_nullhomotopic reduceThree no_extension_of_reduction

/-- The original map has a nonzero actual homotopy-category class. -/
theorem originalReduction_homotopyClass_nonzero :
    (HomotopyCategory.quotient (ModuleCat.{0} ℤ) (.up ℤ)).map originalReductionMap ≠ 0 := by
  intro h
  have h' : (HomotopyCategory.quotient (ModuleCat.{0} ℤ) (.up ℤ)).map originalReductionMap =
      (HomotopyCategory.quotient (ModuleCat.{0} ℤ) (.up ℤ)).map 0 := by simpa only [Functor.map_zero] using h
  exact originalReductionMap_not_nullhomotopic ⟨HomotopyCategory.homotopyOfEq _ _ h'⟩

theorem restricted_single_not_KI : ¬ SingleThree.IsKInjective := by
  intro h
  letI := h
  exact originalReductionMap_not_nullhomotopic
    (CochainComplex.IsKInjective.nonempty_homotopy_zero originalReductionMap
      (integralSequence.cochainTestComplex_acyclic integralSequence_shortExact))

theorem field_single_KI : FieldSingleThree.IsKInjective := by
  letI : CategoryTheory.Injective ThreeField := field_object_injective ThreeField
  exact CochainComplex.isKInjective_single_zero_of_injective ThreeField

theorem restriction_of_field_single_not_KI :
    ¬ ((RestrictThree.mapHomologicalComplex (.up ℤ)).obj FieldSingleThree).IsKInjective := by
  intro h
  letI := h
  let e := (HomologicalComplex.singleMapHomologicalComplex RestrictThree (.up ℤ) 0).app ThreeField
  exact restricted_single_not_KI (CochainComplex.isKInjective_of_iso e)

theorem restriction_does_not_preserve_KI : ¬ RestrictThree.PreservesCochainKInjectives := by
  intro h
  letI := h
  letI := field_single_KI
  exact restriction_of_field_single_not_KI inferInstance

/-- Ground nonflatness is independently witnessed by the actual nonzero
one killed by scalar three in the restricted coefficient module. -/
theorem restricted_three_not_flat : ¬ Module.Flat ℤ ThreeModule := by
  intro h
  letI := h
  have hr : IsRegular (3 : ℤ) := (isRegular_iff_ne_zero).mpr (by norm_num)
  have hi := Module.Flat.isSMulRegular_of_isRegular (M := ThreeModule) hr
  have hz : (3 : ℤ) • (1 : ThreeModule) = 0 := by
    change intToThree (3 : ℤ) * (1 : ZMod 3) = 0
    norm_num [intToThree]
  exact one_ne_zero (hi (hz.trans (smul_zero (3 : ℤ)).symm))

/-- The actual right adjoint is exact, even though it fails universal KI transport. -/
theorem restriction_is_exact : PreservesFiniteLimits RestrictThree ∧ PreservesFiniteColimits RestrictThree := by
  constructor <;> infer_instance

theorem extension_not_left_exact :
    ¬ PreservesFiniteLimits (ModuleCat.extendScalars intToThree) := by
  intro h
  letI := h
  let adj := ModuleCat.extendRestrictScalarsAdj intToThree
  letI : (ModuleCat.extendScalars intToThree).IsLeftAdjoint := adj.isLeftAdjoint
  letI : PreservesFiniteColimits (ModuleCat.extendScalars intToThree) := inferInstance
  letI := field_single_KI
  exact restriction_of_field_single_not_KI
    (adj.isKInjective_map_of_exact_leftAdjoint FieldSingleThree)

/-- The actual three-term acyclic test loses acyclicity under scalar
extension. The proof transposes its original reduction map and an actual
native zero homotopy; it does not assume extension exactness or a result value. -/
theorem extension_of_integral_test_not_acyclic :
    ¬ (((ModuleCat.extendScalars intToThree).mapHomologicalComplex (.up ℤ)).obj IntegralAcyclic).Acyclic := by
  intro h
  let adj := ModuleCat.extendRestrictScalarsAdj intToThree
  let e := (HomologicalComplex.singleMapHomologicalComplex RestrictThree (.up ℤ) 0).app ThreeField
  let f := originalReductionMap ≫ e.inv
  let g := (Adjunction.complexHomEquiv adj (.up ℤ) IntegralAcyclic FieldSingleThree).symm f
  letI := field_single_KI
  let H := CochainComplex.IsKInjective.homotopyZero g h
  have HT := Adjunction.transposeCochainHomotopy adj H
  have HT' : Homotopy f 0 := by
    simpa only [g, Equiv.apply_symm_apply, Adjunction.complexHomEquiv_zero] using HT
  have HF := HT'.compRight e.hom
  apply originalReductionMap_not_nullhomotopic
  refine ⟨?_⟩
  simpa only [f, Category.assoc, Iso.inv_hom_id, Category.comp_id, zero_comp] using HF

example : IntegralAcyclic.Acyclic := integralSequence.cochainTestComplex_acyclic integralSequence_shortExact
example : (IntegralAcyclic.d 0 1).hom (1 : ℤ) = 3 := rfl
example : (IntegralAcyclic.d 1 2).hom (1 : ℤ) = (1 : ZMod 3) := rfl
example : (originalReductionMap.f 0 ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) 0 ThreeModule).hom).hom
    (1 : ℤ) = (1 : ZMod 3) := by
  change ((integralSequence.cochainTestToSingle reduceThree).f 0 ≫
    (HomologicalComplex.singleObjXSelf (.up ℤ) 0 ThreeModule).hom).hom (1 : ℤ) = (1 : ZMod 3)
  rw [integralSequence.cochainTestToSingle_f_zero]
  rfl
example : ¬ Nonempty (Homotopy originalReductionMap 0) := originalReductionMap_not_nullhomotopic
example : FieldSingleThree.IsKInjective ∧ ¬ SingleThree.IsKInjective := ⟨field_single_KI, restricted_single_not_KI⟩
example : PreservesFiniteLimits RestrictThree ∧ PreservesFiniteColimits RestrictThree := restriction_is_exact
example : ¬ PreservesFiniteLimits (ModuleCat.extendScalars intToThree) := extension_not_left_exact
example : ¬ RestrictThree.PreservesCochainKInjectives := restriction_does_not_preserve_KI
example : ¬ Module.Flat ℤ ThreeModule := restricted_three_not_flat
example : (HomotopyCategory.quotient (ModuleCat.{0} ℤ) (.up ℤ)).map originalReductionMap ≠ 0 :=
  originalReduction_homotopyClass_nonzero
example : ¬ (((ModuleCat.extendScalars intToThree).mapHomologicalComplex (.up ℤ)).obj IntegralAcyclic).Acyclic :=
  extension_of_integral_test_not_acyclic
example (n : ℕ) (hn : 1 < n) :
    ¬ ((HomologicalComplex.single (ModuleCat.{0} ℤ) (.up ℤ) 0).obj (ModuleCat.restrictedZMod n)).IsKInjective :=
  ModuleCat.restrictedZMod_single_not_KInjective n hn

abbrev QModule := ModuleCat.of ℚ ℚ
def polynomialBase : ℚ →+* Polynomial ℚ := Polynomial.C
abbrev RestrictPolynomial := ModuleCat.restrictScalars polynomialBase
abbrev CoinducePolynomial := ModuleCat.coextendScalars polynomialBase
local instance coinducePolynomial_additive : CoinducePolynomial.Additive :=
  (ModuleCat.restrictCoextendScalarsAdj polynomialBase).right_adjoint_additive
abbrev PolynomialInjective := CoinducePolynomial.obj QModule

private theorem restrictPolynomial_preservesInjectives : RestrictPolynomial.PreservesInjectiveObjects where
  injective_obj {X} _ := field_object_injective (RestrictPolynomial.obj X)

/-- The field-ground injective criterion earns exactness of actual polynomial
scalar extension, instead of assuming a desired KI or flatness conclusion. -/
theorem polynomialExtension_left_exact : PreservesFiniteLimits (ModuleCat.extendScalars polynomialBase) := by
  let adj := ModuleCat.extendRestrictScalarsAdj polynomialBase
  letI : RestrictPolynomial.PreservesInjectiveObjects := restrictPolynomial_preservesInjectives
  letI : (ModuleCat.extendScalars polynomialBase).PreservesMonomorphisms :=
    Functor.preservesMonomorphisms_of_adjunction_of_preservesInjectiveObjects adj
  letI : (ModuleCat.extendScalars polynomialBase).IsLeftAdjoint := adj.isLeftAdjoint
  letI : PreservesColimits (ModuleCat.extendScalars polynomialBase) := inferInstance
  letI : (ModuleCat.extendScalars polynomialBase).PreservesHomology :=
    Functor.preservesHomology_of_preservesMonos_and_cokernels _
  exact Functor.preservesFiniteLimits_of_preservesHomology _

theorem restrictPolynomial_preserves_KI : RestrictPolynomial.PreservesCochainKInjectives := by
  letI := polynomialExtension_left_exact
  let adj := ModuleCat.extendRestrictScalarsAdj polynomialBase
  letI : (ModuleCat.extendScalars polynomialBase).IsLeftAdjoint := adj.isLeftAdjoint
  letI : PreservesFiniteColimits (ModuleCat.extendScalars polynomialBase) := inferInstance
  exact adj.preservesCochainKInjectives_of_exact_left

theorem polynomialCoinduced_injective : CategoryTheory.Injective PolynomialInjective := by
  letI : CategoryTheory.Injective QModule := field_object_injective QModule
  let adj := ModuleCat.restrictCoextendScalarsAdj polynomialBase
  letI : CoinducePolynomial.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms adj
  infer_instance

abbrev PolynomialSingle := (HomologicalComplex.single (ModuleCat.{0} (Polynomial ℚ)) (.up ℤ) 0).obj PolynomialInjective

theorem polynomial_single_KI : PolynomialSingle.IsKInjective := by
  letI := polynomialCoinduced_injective
  exact CochainComplex.isKInjective_single_zero_of_injective PolynomialInjective

theorem restricted_polynomial_single_KI :
    ((RestrictPolynomial.mapHomologicalComplex (.up ℤ)).obj PolynomialSingle).IsKInjective := by
  letI := restrictPolynomial_preserves_KI
  letI := polynomial_single_KI
  infer_instance

/-- The literal constant-coefficient functional in the actual coinduced carrier. -/
def constantFunctional : PolynomialInjective :=
  (ModuleCat.CoextendScalars.equiv polynomialBase QModule).symm
    { toFun := fun p => p.coeff 0
      map_add' := fun p q => Polynomial.coeff_add p q 0
      map_smul' := fun r p => by
        change (Polynomial.C r * p).coeff 0 = r * p.coeff 0
        exact Polynomial.coeff_C_mul r p 0 }

@[simp] theorem constantFunctional_one : constantFunctional (1 : Polynomial ℚ) = 1 := by
  change (1 : Polynomial ℚ).coeff 0 = 1
  simp

theorem constantFunctional_nonzero : constantFunctional ≠ 0 := by
  intro h
  have h1 := congrArg (fun f : PolynomialInjective => f (1 : Polynomial ℚ)) h
  rw [constantFunctional_one] at h1
  exact one_ne_zero h1

theorem X_kills_constantFunctional : (Polynomial.X : Polynomial ℚ) • constantFunctional = 0 := by
  apply ModuleCat.CoextendScalars.ext
  apply LinearMap.ext
  intro p
  change (p * Polynomial.X).coeff 0 = 0
  simp

/-- This actual injective coefficient module is nonflat over Q[X], as
the nonzero functional killed by the nonzerodivisor X directly witnesses. -/
theorem polynomialCoinduced_not_flat : ¬ Module.Flat (Polynomial ℚ) PolynomialInjective := by
  intro h
  letI := h
  have hr : IsRegular (Polynomial.X : Polynomial ℚ) :=
    (isRegular_iff_ne_zero).mpr Polynomial.X_ne_zero
  have hi := Module.Flat.isSMulRegular_of_isRegular (M := PolynomialInjective) hr
  exact constantFunctional_nonzero (hi (X_kills_constantFunctional.trans
    (smul_zero (Polynomial.X : Polynomial ℚ)).symm))

def doubleQ : QModule ⟶ QModule := 2 • 𝟙 QModule

theorem coinduced_double_detected :
    CoinducePolynomial.map doubleQ constantFunctional (1 : Polynomial ℚ) = 2 := by
  rw [ModuleCat.CoextendScalars.map_apply, constantFunctional_one]
  change (2 : ℕ) • (1 : ℚ) = 2
  norm_num

theorem coinduced_counit_detected :
    (ModuleCat.restrictCoextendScalarsAdj polynomialBase).counit.app QModule constantFunctional = 1 :=
  constantFunctional_one

example : PreservesFiniteLimits (ModuleCat.extendScalars polynomialBase) := polynomialExtension_left_exact
example : PolynomialSingle.IsKInjective := polynomial_single_KI
example : ((RestrictPolynomial.mapHomologicalComplex (.up ℤ)).obj PolynomialSingle).IsKInjective :=
  restricted_polynomial_single_KI
example : constantFunctional ≠ 0 ∧ (Polynomial.X : Polynomial ℚ) • constantFunctional = 0 :=
  ⟨constantFunctional_nonzero, X_kills_constantFunctional⟩
example : CoinducePolynomial.map doubleQ constantFunctional (1 : Polynomial ℚ) = 2 := coinduced_double_detected
example : (ModuleCat.restrictCoextendScalarsAdj polynomialBase).counit.app QModule constantFunctional = 1 :=
  coinduced_counit_detected
example : CategoryTheory.Injective PolynomialInjective ∧ ¬ Module.Flat (Polynomial ℚ) PolynomialInjective :=
  ⟨polynomialCoinduced_injective, polynomialCoinduced_not_flat⟩
example : (((CoinducePolynomial).mapHomologicalComplex (.up ℤ)).obj
    ((HomologicalComplex.single (ModuleCat.{0} ℚ) (.up ℤ) 0).obj QModule)).IsKInjective := by
  letI : CategoryTheory.Injective QModule := field_object_injective QModule
  letI := CochainComplex.isKInjective_single_zero_of_injective QModule
  exact ModuleCat.coextendScalars_isKInjective polynomialBase _

end MathlibExtTest.KInjectiveScalarRestriction
