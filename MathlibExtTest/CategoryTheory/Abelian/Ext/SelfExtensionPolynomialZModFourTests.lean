/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Abelian.Ext.SelfExtensionPolynomial
import MathlibExt.CategoryTheory.Abelian.Ext.InjectiveGradedRing
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Data.ZMod.Basic

/-!
# The actual ZMod4 self extension and its polynomial algebra

The real quotient action gives the native row ZMod2 → ZMod4 → ZMod2, with the first
map sending 1 to 2. Finite exactness and the native free middle module supply every
hypothesis of the generic polynomial theorem. Every ordinary map back kills the
inclusion by actual R-linearity and the quotient action.

All Ext groups are computed in ModuleCat (ZMod 4). The square-zero ideal (2) belongs
to the characteristic-four coefficient ring; the endomorphism and Ext coefficient
maps have characteristic two. Native exactness proves that every generator power
is nonzero and every homogeneous class is zero or that power before any polynomial
presentation is used. Enough injectives supplies the actual resolution below.

The raw degree-one generator is built before its Ext comparison: choose only a
representative of the known degree-zero unit, extend it injectively and descend its
differential through the actual quotient, with the native minus sign. The raw graded
endomorphism ring already has its independently descended product. Native polynomial
evaluation at this raw generator is then shown to agree with the two earned ring
comparisons. Injectivity uses the independently earned additive basis, while
surjectivity uses native homogeneous generation and negative-degree vanishing.

The same structural Hom coordinates are exercised with target ZMod2 × ZMod2:
the two ordinary coordinate maps give distinct classes in every degree in Ext
carrier universe one, while the actual ordinary maps remain in universe zero.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CochainComplex HomComplex Abelian

namespace SelfExtensionPolynomialZModFourTests

private abbrev R := ZMod 4
private abbrev k := ZMod 2
private def quotientRingHom : R →+* k := ZMod.castHom (by decide : 2 ∣ 4) k
local instance : Algebra R k := quotientRingHom.toAlgebra

private abbrev C := ModuleCat.{0} R
local instance : HasExt.{0} C := hasExt_of_enoughInjectives C
private abbrev Q : C := ModuleCat.of R k
private abbrev Free : C := ModuleCat.of R R
private abbrev DoubledQ : C := ModuleCat.of R (k × k)
private def rawUnit : k := 1

private def inclusion : Q ⟶ Free := ModuleCat.ofHom
  { toFun := fun x => (2 : R) * (x.val : R)
    map_add' := by decide
    map_smul' := by decide }
private def quotient : Free ⟶ Q := ModuleCat.ofHom (Algebra.linearMap R k)

private lemma inclusion_one : inclusion.hom (1 : k) = (2 : R) := by decide
private lemma two_smul_quotient (x : k) : (2 : R) • x = 0 :=
  (by decide : ∀ x : k, (2 : R) • x = 0) x

private lemma row_zero : inclusion ≫ quotient = 0 := by
  apply ModuleCat.hom_ext
  exact LinearMap.ext (by decide : ∀ x : k, quotient.hom (inclusion.hom x) = 0)

private abbrev S : ShortComplex C := ShortComplex.mk inclusion quotient row_zero
private instance : Mono inclusion :=
  (ModuleCat.mono_iff_injective inclusion).mpr (by decide)
private instance : Epi quotient :=
  (ModuleCat.epi_iff_surjective quotient).mpr (by decide)
private instance : Projective Free := inferInstance

private lemma row_exact : S.Exact := by
  apply (ShortComplex.moduleCat_exact_iff S).mpr
  exact (by decide : ∀ x : R, quotient.hom x = 0 → ∃ y : k, inclusion.hom y = x)

private lemma row_shortExact : S.ShortExact where
  mono_f := inferInstance
  epi_g := inferInstance
  exact := row_exact

private lemma every_back_map_kills_inclusion_of_two_smul {Y : C}
    (hY : ∀ y : Y, (2 : R) • y = 0) (s : Free ⟶ Y) : inclusion ≫ s = 0 := by
  have htwo : s.hom (2 : R) = 0 := by
    have h := s.hom.map_smul (2 : R) (1 : R)
    have hsource : (2 : R) • (1 : R) = (2 : R) := by decide
    rw [hsource, hY] at h
    exact h
  apply ModuleCat.hom_ext
  ext x
  have hx : x = 0 ∨ x = 1 := by fin_cases x <;> simp
  rcases hx with rfl | rfl
  · simp
  · change s.hom (inclusion.hom (1 : k)) = 0
    rw [inclusion_one, htwo]

private lemma every_back_map_kills_inclusion (s : Free ⟶ Q) : inclusion ≫ s = 0 :=
  every_back_map_kills_inclusion_of_two_smul two_smul_quotient s

private lemma every_doubled_back_map_kills_inclusion (s : Free ⟶ DoubledQ) :
    inclusion ≫ s = 0 :=
  every_back_map_kills_inclusion_of_two_smul
    (by decide : ∀ x : k × k, (2 : R) • x = 0) s

private def firstCoordinate : Q ⟶ DoubledQ := ModuleCat.ofHom (LinearMap.inl R k k)
private def secondCoordinate : Q ⟶ DoubledQ := ModuleCat.ofHom (LinearMap.inr R k k)

private lemma coordinates_ne : firstCoordinate ≠ secondCoordinate := by
  intro h
  have hvalue := ConcreteCategory.congr_hom h (1 : k)
  have hfirst := congrArg Prod.fst hvalue
  change (1 : k) = 0 at hfirst
  exact (by decide : (1 : k) ≠ 0) hfirst

private def alpha : Ext.{0} Q Q 1 := row_shortExact.extClass

-- Native powers are formed before the polynomial or additive-basis presentation.
private def nativePowerClass : (n : ℕ) → Ext.{0} Q Q n
  | 0 => Ext.mk₀ (𝟙 Q)
  | n + 1 => alpha.comp (nativePowerClass n) (add_comm 1 n)

private lemma actual_self_map_zero_or_id (f : Q ⟶ Q) : f = 0 ∨ f = 𝟙 Q := by
  have hf : f.hom (1 : k) = 0 ∨ f.hom (1 : k) = 1 := by
    fin_cases (f.hom (1 : k)) <;> simp
  rcases hf with hf | hf
  · left
    apply ModuleCat.hom_ext
    ext x
    have hx : x = 0 ∨ x = 1 := by fin_cases x <;> simp
    rcases hx with rfl | rfl <;> simp [hf]
  · right
    apply ModuleCat.hom_ext
    ext x
    have hx : x = 0 ∨ x = 1 := by fin_cases x <;> simp
    rcases hx with rfl | rfl <;> simp [hf]

private lemma nativePowerClass_eq_coordinate (n : ℕ) :
    nativePowerClass n = Ext.selfExtensionHomAddEquiv inclusion quotient row_zero
      row_shortExact every_back_map_kills_inclusion n (𝟙 Q) := by
  induction n with
  | zero =>
    rw [Ext.selfExtensionHomAddEquiv_zero_apply]
    rfl
  | succ n ih =>
    rw [Ext.selfExtensionHomAddEquiv_succ_apply, ← ih]
    rfl

private lemma nativePowerClass_nonzero (n : ℕ) : nativePowerClass n ≠ 0 := by
  intro h
  let e : (Q ⟶ Q) ≃+ Ext.{0} Q Q n := Ext.selfExtensionHomAddEquiv
    inclusion quotient row_zero row_shortExact every_back_map_kills_inclusion n
  rw [nativePowerClass_eq_coordinate] at h
  have hId : (𝟙 Q) = 0 := e.injective (h.trans e.map_zero.symm)
  have h₁ := ConcreteCategory.congr_hom hId (1 : k)
  change (1 : k) = 0 at h₁
  exact (by decide : (1 : k) ≠ 0) h₁

-- Generation is proved from native exactness, without a polynomial/basis outcome.
private lemma every_native_class_zero_or_power (n : ℕ) (x : Ext.{0} Q Q n) :
    x = 0 ∨ x = nativePowerClass n := by
  let e : (Q ⟶ Q) ≃+ Ext.{0} Q Q n := Ext.selfExtensionHomAddEquiv
    inclusion quotient row_zero row_shortExact every_back_map_kills_inclusion n
  obtain ⟨f, hf⟩ := e.surjective x
  rcases actual_self_map_zero_or_id f with rfl | rfl
  · left
    exact hf.symm.trans e.map_zero
  · right
    exact hf.symm.trans (nativePowerClass_eq_coordinate n).symm

private lemma nativePowerClass_homogeneous (n : ℕ) :
    DirectSum.of (fun m : ℕ => Ext.{0} Q Q m) n (nativePowerClass n) =
      (DirectSum.of (fun m : ℕ => Ext.{0} Q Q m) 1 alpha) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, ← ih, DirectSum.of_mul_of]
    rfl

private def I : InjectiveResolution Q := InjectiveResolution.of Q
private def knownUnit : Ext.{0} Q Q 0 := Ext.mk₀ (𝟙 Q)

private lemma knownUnit_representative_exists :
    ∃ (f : Q ⟶ I.cocomplex.X 0) (hf : f ≫ I.cocomplex.d 0 1 = 0),
      I.extMk f 1 rfl hf = knownUnit := I.extMk_surjective knownUnit 1 rfl

private def f₁ : Q ⟶ I.cocomplex.X 0 := knownUnit_representative_exists.choose
private def f₁_cocycle : f₁ ≫ I.cocomplex.d 0 1 = 0 :=
  knownUnit_representative_exists.choose_spec.choose
private lemma f₁_knownUnit : I.extMk f₁ 1 rfl f₁_cocycle = knownUnit :=
  knownUnit_representative_exists.choose_spec.choose_spec

private def f₂ : Free ⟶ I.cocomplex.X 0 := Injective.factorThru f₁ inclusion
private lemma inclusion_f₂ : inclusion ≫ f₂ = f₁ := Injective.comp_factorThru f₁ inclusion
private lemma inclusion_f₂_d : inclusion ≫ (f₂ ≫ I.cocomplex.d 0 1) = 0 := by
  rw [← Category.assoc, inclusion_f₂, f₁_cocycle]

private def u : Q ⟶ I.cocomplex.X 1 :=
  row_exact.descToInjective (f₂ ≫ I.cocomplex.d 0 1) inclusion_f₂_d
private lemma quotient_u : quotient ≫ u = f₂ ≫ I.cocomplex.d 0 1 :=
  row_exact.comp_descToInjective (f₂ ≫ I.cocomplex.d 0 1) inclusion_f₂_d
private def f₃ : Q ⟶ I.cocomplex.X 1 := -u

private lemma f₃_boundary_sign :
    (1 : ℤ).negOnePow • quotient ≫ f₃ = f₂ ≫ I.cocomplex.d 0 1 := by
  simpa only [f₃, Int.negOnePow_one, Units.neg_smul, one_smul, neg_comp, comp_neg,
    neg_neg] using quotient_u

private lemma f₃_cocycle : f₃ ≫ I.cocomplex.d 1 2 = 0 := by
  apply (cancel_epi quotient).1
  rw [f₃, ← Category.assoc, comp_neg, quotient_u, neg_comp, Category.assoc,
    HomologicalComplex.d_comp_d, comp_zero, neg_zero, comp_zero]

private def sourceCocycle :
    Cocycle ((CochainComplex.singleFunctor C 0).obj Q) I.cochainComplex 1 :=
  Cocycle.fromSingleMk (f₃ ≫ (I.cochainComplexXIso 1 1 rfl).inv)
    (zero_add 1) 2 (by decide) (by
      simp [I.cochainComplex_d _ _ _ 1 2 rfl rfl, reassoc_of% f₃_cocycle])

private def sourceClass :
    CohomologyClass ((CochainComplex.singleFunctor C 0).obj Q) I.cochainComplex 1 :=
  CohomologyClass.mk sourceCocycle

-- This actual raw generator is formed before the Ext or polynomial comparison.
private def rawGeneratorClass : CohomologyClass I.cochainComplex I.cochainComplex 1 :=
  CohomologyClass.liftClassOfQuasiIso I.ι' sourceClass
private def rawGenerator : ⨁ z : ℤ, CohomologyClass I.cochainComplex I.cochainComplex z :=
  DirectSum.of _ 1 rawGeneratorClass

private def nativeGenerator : ⨁ n : ℕ, Ext.{0} Q Q n := DirectSum.of _ 1 alpha
private def polynomialEquiv : Polynomial k ≃+* ⨁ n : ℕ, Ext.{0} Q Q n :=
  ModuleCat.selfExtensionPolynomialRingEquiv R inclusion quotient row_zero row_shortExact
    every_back_map_kills_inclusion

private def rawCoefficientHom :
    k →+* ⨁ z : ℤ, CohomologyClass I.cochainComplex I.cochainComplex z :=
  I.gradedRingHom.comp (ModuleCat.zmodTwoSelfExtCoefficientHom R)

private def rawPolynomialHom :
    Polynomial k →+* ⨁ z : ℤ, CohomologyClass I.cochainComplex I.cochainComplex z :=
  Polynomial.eval₂RingHom' rawCoefficientHom rawGenerator (by
    intro c
    have hc : c = 0 ∨ c = 1 := by fin_cases c <;> simp
    rcases hc with rfl | rfl <;> simp)

private lemma rawPolynomialHom_X : rawPolynomialHom Polynomial.X = rawGenerator := by
  change Polynomial.X.eval₂ rawCoefficientHom rawGenerator = _
  simp

private lemma f₃_extClass : I.extMk f₃ 2 rfl f₃_cocycle = alpha := by
  have h := I.extClass_comp_extMk row_shortExact f₁ f₂ inclusion_f₂
    1 rfl f₃ f₃_boundary_sign 2 rfl
  change alpha.comp (I.extMk f₁ 1 rfl f₁_cocycle) (by decide : 1 + 0 = 1) =
    I.extMk f₃ 2 rfl f₃_cocycle at h
  rw [f₁_knownUnit] at h
  simpa only [knownUnit, Ext.comp_mk₀_id] using h.symm

private lemma sourceClass_ext : I.extEquivCohomologyClass.symm sourceClass = alpha := by
  simpa only [InjectiveResolution.extMk, sourceClass, sourceCocycle] using f₃_extClass

private lemma nativeGenerator_maps_to_raw : I.gradedRingHom nativeGenerator = rawGenerator := by
  rw [nativeGenerator, I.gradedRingHom_of]
  have hE : I.extEquivCohomologyClass alpha = sourceClass := by
    rw [← sourceClass_ext, Equiv.apply_symm_apply]
  rw [hE]
  rfl

private lemma actual_raw_power_nonzero (n : ℕ) : rawGenerator ^ n ≠ 0 := by
  intro h
  have hm : I.gradedRingHom
      (DirectSum.of (fun m : ℕ => Ext.{0} Q Q m) n (nativePowerClass n)) = 0 := by
    rw [nativePowerClass_homogeneous, map_pow]
    change (I.gradedRingHom nativeGenerator) ^ n = 0
    rw [nativeGenerator_maps_to_raw]
    exact h
  rw [I.gradedRingHom_of] at hm
  have hclass : CohomologyClass.liftClassOfQuasiIso I.ι'
      (I.extEquivCohomologyClass (nativePowerClass n)) = 0 := by
    apply DirectSum.of_injective
      (β := fun z : ℤ => CohomologyClass I.cochainComplex I.cochainComplex z) (n : ℤ)
    simpa only [map_zero] using hm
  have hpre := congrArg (fun σ => CohomologyClass.precomp I.ι' σ) hclass
  rw [CohomologyClass.precomp_liftClassOfQuasiIso, map_zero] at hpre
  have hext := congrArg (fun σ => I.extEquivCohomologyClass.symm σ) hpre
  rw [Equiv.symm_apply_apply, I.extEquivCohomologyClass_symm_zero] at hext
  exact nativePowerClass_nonzero n hext

private lemma every_raw_homogeneous_class_zero_or_power (n : ℕ)
    (σ : CohomologyClass I.cochainComplex I.cochainComplex (n : ℤ)) :
    DirectSum.of (fun z : ℤ => CohomologyClass I.cochainComplex I.cochainComplex z)
        (n : ℤ) σ = 0 ∨
      DirectSum.of (fun z : ℤ => CohomologyClass I.cochainComplex I.cochainComplex z)
        (n : ℤ) σ = rawGenerator ^ n := by
  let x : Ext.{0} Q Q n :=
    I.extEquivCohomologyClass.symm (CohomologyClass.precomp I.ι' σ)
  have hmodel : I.gradedRingHom (DirectSum.of (fun m : ℕ => Ext.{0} Q Q m) n x) =
      DirectSum.of (fun z : ℤ => CohomologyClass I.cochainComplex I.cochainComplex z)
        (n : ℤ) σ := by
    rw [I.gradedRingHom_of]
    change DirectSum.of _ (n : ℤ)
      (CohomologyClass.liftClassOfQuasiIso I.ι'
        (I.extEquivCohomologyClass
          (I.extEquivCohomologyClass.symm (CohomologyClass.precomp I.ι' σ)))) = _
    rw [Equiv.apply_symm_apply, CohomologyClass.liftClassOfQuasiIso_precomp]
  rcases every_native_class_zero_or_power n x with hx | hx
  · left
    rw [← hmodel, hx, map_zero, map_zero]
  · right
    rw [← hmodel, hx, nativePowerClass_homogeneous, map_pow]
    exact congrArg (fun a => a ^ n) nativeGenerator_maps_to_raw

private lemma rawPolynomialHom_eq_composite (f : Polynomial k) :
    rawPolynomialHom f = I.gradedRingEquiv (polynomialEquiv f) := by
  refine Polynomial.induction_on' f (fun f g hf hg => ?_) (fun n c => ?_)
  · rw [map_add, map_add, map_add, hf, hg]
  · change (Polynomial.monomial n c).eval₂ rawCoefficientHom rawGenerator = _
    rw [Polynomial.eval₂_monomial, polynomialEquiv,
      ModuleCat.selfExtensionPolynomialRingEquiv_monomial, map_mul, map_pow]
    change rawCoefficientHom c * rawGenerator ^ n =
      I.gradedRingHom (ModuleCat.zmodTwoSelfExtCoefficientHom R c) *
        (I.gradedRingHom nativeGenerator) ^ n
    rw [nativeGenerator_maps_to_raw]
    rfl

private lemma rawPolynomialHom_injective : Function.Injective rawPolynomialHom := by
  intro f g h
  apply polynomialEquiv.injective
  apply I.gradedRingEquiv.injective
  simpa only [← rawPolynomialHom_eq_composite] using h

private lemma rawPolynomialHom_surjective : Function.Surjective rawPolynomialHom := by
  intro x
  refine DirectSum.induction_on x ⟨0, by simp⟩ (fun z σ => ?_)
    (fun x y hx hy => ?_)
  · cases z with
    | ofNat n =>
      rcases every_raw_homogeneous_class_zero_or_power n σ with hzero | hpower
      · exact ⟨0, by simpa only [map_zero] using hzero.symm⟩
      · refine ⟨Polynomial.X ^ n, ?_⟩
        rw [map_pow, rawPolynomialHom_X]
        exact hpower.symm
    | negSucc n =>
      have hσ := I.endCohomologyClass_eq_zero_of_neg (n := Int.negSucc n) (by omega) σ
      exact ⟨0, by simp only [hσ, map_zero]⟩
  · rcases hx with ⟨p, hp⟩
    rcases hy with ⟨q, hq⟩
    refine ⟨p + q, ?_⟩
    rw [map_add, hp, hq]

example : S.ShortExact := row_shortExact

example : Projective Free := inferInstance

example (s : Free ⟶ Q) : inclusion ≫ s = 0 := every_back_map_kills_inclusion s

example : (2 : ⨁ n : ℕ, Ext.{0} Q Q n) = 0 := ModuleCat.zmodTwoSelfExt_two_eq_zero R

example : polynomialEquiv Polynomial.X = nativeGenerator :=
  ModuleCat.selfExtensionPolynomialRingEquiv_X R inclusion quotient row_zero row_shortExact
    every_back_map_kills_inclusion

example : Function.Bijective polynomialEquiv := polynomialEquiv.bijective

example : rawPolynomialHom Polynomial.X = rawGenerator := by
  exact rawPolynomialHom_X

example : Function.Injective rawPolynomialHom := rawPolynomialHom_injective

example : Function.Surjective rawPolynomialHom := rawPolynomialHom_surjective

example (n : ℕ) : rawGenerator ^ n ≠ 0 := by
  exact actual_raw_power_nonzero n

example (n : ℕ) (x : Ext.{0} Q Q n) : x = 0 ∨ x = nativePowerClass n :=
  every_native_class_zero_or_power n x

example (n : ℕ) (σ : CohomologyClass I.cochainComplex I.cochainComplex (n : ℤ)) :
    DirectSum.of (fun z : ℤ => CohomologyClass I.cochainComplex I.cochainComplex z)
        (n : ℤ) σ = 0 ∨
      DirectSum.of (fun z : ℤ => CohomologyClass I.cochainComplex I.cochainComplex z)
        (n : ℤ) σ = rawGenerator ^ n :=
  every_raw_homogeneous_class_zero_or_power n σ

example (n : ℕ) :
    letI : HasExt.{1} C := HasExt.standard C
    let e : (Q ⟶ DoubledQ) ≃+ Ext.{1} Q DoubledQ n := Ext.selfExtensionHomAddEquiv
      inclusion quotient row_zero row_shortExact every_doubled_back_map_kills_inclusion n
    e firstCoordinate ≠ e secondCoordinate := by
  letI : HasExt.{1} C := HasExt.standard C
  let e : (Q ⟶ DoubledQ) ≃+ Ext.{1} Q DoubledQ n := Ext.selfExtensionHomAddEquiv
    inclusion quotient row_zero row_shortExact every_doubled_back_map_kills_inclusion n
  change e firstCoordinate ≠ e secondCoordinate
  intro h
  exact coordinates_ne (e.injective h)

end SelfExtensionPolynomialZModFourTests
