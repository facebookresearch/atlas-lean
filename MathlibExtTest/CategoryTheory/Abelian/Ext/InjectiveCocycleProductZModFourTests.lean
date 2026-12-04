/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Abelian.Ext.InjectiveCocycleProduct
import MathlibExt.CategoryTheory.Abelian.Ext.InjectiveCocycleProductNaturality
import MathlibExt.CategoryTheory.Abelian.Ext.InjectiveCocycleProductSizeEquiv
import MathlibExt.CategoryTheory.Abelian.Ext.InjectiveCocycleProductComponents
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Data.ZMod.Basic

/-!
# A nonzero positive-by-positive injective cocycle product

Work in modules over `R = ℤ/4`, with `Q = ℤ/2` carrying the actual quotient-ring action.
The row `Q → R → Q`, whose first map takes `1` to `2`, is short exact and nonsplit.
Its native Ext class `α` and its square are nonzero: native contravariant exactness
would otherwise lift the identity through a retraction, or lift `α` through a positive
Ext group from the projective free module `R`.

Choose an arbitrary native injective resolution of `Q`. A representative of the known
degree-zero unit is extended across the actual inclusion by injectivity. Exactness
then produces the degree-one boundary representative, with the native minus sign.
This cocycle and its KI-earned lifted second factor define the new quotient product
before its comparison with `α²`. The comparison proves that the actual degree-two class,
its singleton component and its value on the preformed unit of `Q` are nonzero.
No periodic resolution or prescribed lifted component is used.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CochainComplex HomComplex Abelian

namespace InjectiveCocycleProductZModFourTests

private abbrev R := ZMod 4
private abbrev k := ZMod 2

private def quotientRingHom : R →+* k := ZMod.castHom (by decide : 2 ∣ 4) k

-- Use the actual quotient algebra, and hence its native module action.
local instance : Algebra R k := quotientRingHom.toAlgebra

private abbrev C := ModuleCat.{0} R
private abbrev Q : C := ModuleCat.of R k
private abbrev Free : C := ModuleCat.of R R

-- This raw input is formed before any resolution, Ext class or product comparison.
private def rawUnit : k := 1

private def inclusion : Q ⟶ Free := ModuleCat.ofHom
  { toFun := fun x => (2 : R) * (x.val : R)
    map_add' := by decide
    map_smul' := by decide }

private def quotient : Free ⟶ Q := ModuleCat.ofHom (Algebra.linearMap R k)

private lemma inclusion_one : inclusion.hom (1 : k) = (2 : R) := by decide
private lemma quotient_two : quotient.hom (2 : R) = (0 : k) := by decide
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

private lemma no_retraction : ¬ ∃ s : Free ⟶ Q, inclusion ≫ s = 𝟙 Q := by
  rintro ⟨s, hs⟩
  have htwo : s.hom (2 : R) = 0 := by
    have h := s.hom.map_smul (2 : R) (1 : R)
    have hsource : (2 : R) • (1 : R) = (2 : R) := by decide
    rw [hsource, two_smul_quotient] at h
    exact h
  have h := ConcreteCategory.congr_hom hs (1 : k)
  change s.hom (inclusion.hom (1 : k)) = 1 at h
  rw [inclusion_one, htwo] at h
  exact (by decide : (0 : k) ≠ 1) h

private def alpha : Ext.{0} Q Q 1 := row_shortExact.extClass

private lemma alpha_nonzero : alpha ≠ 0 := by
  intro h
  have hunit : row_shortExact.extClass.comp (Ext.mk₀ (𝟙 Q)) (add_zero 1) = 0 := by
    simpa only [Ext.comp_mk₀_id] using h
  obtain ⟨e, he⟩ := Ext.contravariant_sequence_exact₁ row_shortExact Q
    (Ext.mk₀ (𝟙 Q)) (add_zero 1) hunit
  obtain ⟨s, rfl⟩ := (Ext.mk₀_bijective Free Q).surjective e
  have hs : inclusion ≫ s = 𝟙 Q := by
    apply (Ext.mk₀_bijective Q Q).injective
    simpa only [Ext.mk₀_comp_mk₀] using he
  exact no_retraction ⟨s, hs⟩

private def alphaSquare : Ext.{0} Q Q 2 := alpha.comp alpha rfl

private lemma alphaSquare_nonzero : alphaSquare ≠ 0 := by
  intro h
  have hx : row_shortExact.extClass.comp alpha (by decide : 1 + 1 = 2) = 0 := h
  obtain ⟨e, he⟩ := Ext.contravariant_sequence_exact₁ row_shortExact Q alpha
    (by decide : 1 + 1 = 2) hx
  have hezero : e = 0 := Ext.eq_zero_of_projective e
  rw [hezero, Ext.comp_zero] at he
  exact alpha_nonzero he.symm

private def I : InjectiveResolution Q := InjectiveResolution.of Q

private def knownUnit : Ext.{0} Q Q 0 := Ext.mk₀ (𝟙 Q)

-- Choose a representative only of the previously specified degree-zero unit.
private lemma knownUnit_representative_exists :
    ∃ (f : Q ⟶ I.cocomplex.X 0) (hf : f ≫ I.cocomplex.d 0 1 = 0),
      I.extMk f 1 rfl hf = knownUnit :=
  I.extMk_surjective knownUnit 1 rfl

private def f₁ : Q ⟶ I.cocomplex.X 0 := knownUnit_representative_exists.choose

private def f₁_cocycle : f₁ ≫ I.cocomplex.d 0 1 = 0 :=
  knownUnit_representative_exists.choose_spec.choose

private lemma f₁_knownUnit : I.extMk f₁ 1 rfl f₁_cocycle = knownUnit :=
  knownUnit_representative_exists.choose_spec.choose_spec

private def f₂ : Free ⟶ I.cocomplex.X 0 := Injective.factorThru f₁ inclusion

private lemma inclusion_f₂ : inclusion ≫ f₂ = f₁ :=
  Injective.comp_factorThru f₁ inclusion

private lemma inclusion_f₂_d : inclusion ≫ (f₂ ≫ I.cocomplex.d 0 1) = 0 := by
  rw [← Category.assoc, inclusion_f₂, f₁_cocycle]

private def u : Q ⟶ I.cocomplex.X 1 :=
  row_exact.descToInjective (f₂ ≫ I.cocomplex.d 0 1) inclusion_f₂_d

private lemma quotient_u : quotient ≫ u = f₂ ≫ I.cocomplex.d 0 1 :=
  row_exact.comp_descToInjective (f₂ ≫ I.cocomplex.d 0 1) inclusion_f₂_d

-- The minus is required by the native m=1 Ext-boundary convention.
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

private def liftedCocycle : Cocycle I.cochainComplex I.cochainComplex 1 :=
  CohomologyClass.liftCocycleOfQuasiIso I.ι' sourceClass

private def productCocycle :
    Cocycle ((CochainComplex.singleFunctor C 0).obj Q) I.cochainComplex 2 :=
  sourceCocycle.comp liftedCocycle rfl

private def productClass :
    CohomologyClass ((CochainComplex.singleFunctor C 0).obj Q) I.cochainComplex 2 :=
  I.cohomologyClassProduct I sourceClass sourceClass rfl

private lemma productClass_representative :
    productClass = CohomologyClass.mk productCocycle :=
  I.cohomologyClassProduct_mk I sourceCocycle sourceClass rfl

private def rawProductComponent : Q ⟶ I.cocomplex.X 2 :=
  I.cohomologyClassProductComponent I sourceCocycle sourceClass rfl ≫
    (I.cochainComplexXIso 2 2 rfl).hom

private def rawProductValue : I.cocomplex.X 2 := rawProductComponent.hom rawUnit

private lemma rawProductComponent_formula :
    rawProductComponent =
      ((f₃ ≫ (I.cochainComplexXIso 1 1 rfl).inv) ≫
        liftedCocycle.val.v 1 2 rfl) ≫ (I.cochainComplexXIso 2 2 rfl).hom := by
  rw [rawProductComponent, I.cohomologyClassProductComponent_formula I]
  change ((Cochain.fromSingleEquiv (zero_add 1)
    (Cochain.fromSingleMk (f₃ ≫ (I.cochainComplexXIso 1 1 rfl).inv) (zero_add 1))) ≫
      liftedCocycle.val.v 1 2 rfl) ≫ (I.cochainComplexXIso 2 2 rfl).hom = _
  rw [Cochain.fromSingleEquiv_fromSingleMk]

-- The actual raw cocycle/product above precedes its Ext-chart comparison.
private lemma f₃_extClass : I.extMk f₃ 2 rfl f₃_cocycle = alpha := by
  have h := I.extClass_comp_extMk row_shortExact f₁ f₂ inclusion_f₂
    1 rfl f₃ f₃_boundary_sign 2 rfl
  change alpha.comp (I.extMk f₁ 1 rfl f₁_cocycle) (by decide : 1 + 0 = 1) =
      I.extMk f₃ 2 rfl f₃_cocycle at h
  rw [f₁_knownUnit] at h
  simpa only [knownUnit, Ext.comp_mk₀_id] using h.symm

private lemma sourceClass_ext : I.extEquivCohomologyClass.symm sourceClass = alpha := by
  simpa only [InjectiveResolution.extMk, sourceClass, sourceCocycle] using f₃_extClass

private lemma sourceClass_nonzero : sourceClass ≠ 0 := by
  intro h
  have hx := sourceClass_ext
  rw [h, I.extEquivCohomologyClass_symm_zero] at hx
  exact alpha_nonzero hx.symm

private lemma productClass_ext :
    I.extEquivCohomologyClass.symm productClass = alphaSquare := by
  have h := I.cohomologyClassProduct_ext I sourceClass sourceClass
    (by decide : 1 + 1 = 2)
  simpa only [productClass, sourceClass_ext, alphaSquare] using h

private lemma productClass_nonzero : productClass ≠ 0 := by
  intro h
  have hx := productClass_ext
  rw [h, I.extEquivCohomologyClass_symm_zero] at hx
  exact alphaSquare_nonzero hx.symm

private lemma rawProductComponent_nonzero : rawProductComponent ≠ 0 := by
  intro h
  have hcomponent :
      Cochain.fromSingleEquiv (X := Q) (K := I.cochainComplex)
        (p := 0) (q := 2) (n := 2) (zero_add 2) (productCocycle : Cochain _ _ 2) = 0 := by
    apply (cancel_mono (I.cochainComplexXIso 2 2 rfl).hom).1
    simpa only [rawProductComponent, zero_comp] using h
  have hcochain : (productCocycle : Cochain _ _ 2) = 0 := by
    apply (Cochain.fromSingleEquiv (X := Q) (K := I.cochainComplex)
      (p := 0) (q := 2) (n := 2) (zero_add 2)).injective
    simpa only [map_zero] using hcomponent
  have hcocycle : productCocycle = 0 := Cocycle.ext hcochain
  apply productClass_nonzero
  rw [productClass_representative, hcocycle, CohomologyClass.mk_zero]

private lemma rawProductValue_nonzero : rawProductValue ≠ 0 := by
  intro h
  apply rawProductComponent_nonzero
  apply ModuleCat.hom_ext
  refine LinearMap.ext (fun x : k => ?_)
  have hx : x = 0 ∨ x = 1 := (by decide : ∀ x : k, x = 0 ∨ x = 1) x
  rcases hx with rfl | rfl
  · exact rawProductComponent.hom.map_zero
  · change rawProductComponent.hom rawUnit = 0
    exact h

private lemma rawProductValue_two_smul_zero : (2 : R) • rawProductValue = 0 := by
  rw [rawProductValue, ← rawProductComponent.hom.map_smul, two_smul_quotient, map_zero]

-- The same actual short exact row checks the shared product in every positive degree.
-- This is a dimension-shifting argument, not a prescribed periodic resolution.
private def positivePower : (n : ℕ) → Ext.{0} Q Q (n + 1)
  | 0 => alpha
  | n + 1 => alpha.comp (positivePower n) (by omega)

private lemma positivePower_nonzero (n : ℕ) : positivePower n ≠ 0 := by
  induction n with
  | zero => exact alpha_nonzero
  | succ n ih =>
      intro h
      have hx : row_shortExact.extClass.comp (positivePower n)
          (show 1 + (n + 1) = n + 2 by omega) = 0 := h
      obtain ⟨e, he⟩ := Ext.contravariant_sequence_exact₁ row_shortExact Q
        (positivePower n) (by omega) hx
      have hezero : e = 0 := Ext.eq_zero_of_projective e
      rw [hezero, Ext.comp_zero] at he
      exact ih he.symm

private def rawPositivePower : (n : ℕ) →
    CohomologyClass ((CochainComplex.singleFunctor C 0).obj Q) I.cochainComplex (n + 1)
  | 0 => sourceClass
  | n + 1 => I.cohomologyClassProduct I sourceClass (rawPositivePower n) (by omega)

private lemma rawPositivePower_ext (n : ℕ) :
    I.extEquivCohomologyClass.symm (rawPositivePower n) = positivePower n := by
  induction n with
  | zero => exact sourceClass_ext
  | succ n ih =>
      change I.extEquivCohomologyClass.symm
        (I.cohomologyClassProduct I sourceClass (rawPositivePower n)
          (show (1 : ℤ) + (n + 1) = n + 2 by omega)) = _
      rw [I.cohomologyClassProduct_ext I (a := 1) (b := n + 1) (c := n + 2)
        sourceClass (rawPositivePower n) (by omega), sourceClass_ext, ih]
      rfl

private lemma rawPositivePower_nonzero (n : ℕ) : rawPositivePower n ≠ 0 := by
  intro h
  have hx := rawPositivePower_ext n
  rw [h, I.extEquivCohomologyClass_symm_zero] at hx
  exact positivePower_nonzero n hx.symm

section LargerCarrier

-- ModuleCat0 has Hom universe0 and object universe1. The actual standard derived
-- category therefore supplies carrier universe1 without changing the raw quotient.
local instance : HasDerivedCategory.{1} C := HasDerivedCategory.standard C
local instance : HasExt.{1} C := HasExt.standard C

private def largerAlpha : Ext.{1} Q Q 1 := Ext.chgUniv.{1} alpha
private def largerAlphaSquare : Ext.{1} Q Q 2 := largerAlpha.comp largerAlpha rfl

private lemma largerAlphaSquare_eq_chgUniv :
    largerAlphaSquare = Ext.chgUniv.{1} alphaSquare := by
  symm
  exact Ext.chgUniv_comp alpha alpha rfl

private lemma largerAlphaSquare_nonzero : largerAlphaSquare ≠ 0 := by
  intro h
  have hzero : Ext.chgUniv.{1} (0 : Ext.{0} Q Q 2) = (0 : Ext.{1} Q Q 2) := by
    rw [← Ext.sizeEquiv_apply_eq_chgUniv]
    exact (Ext.sizeEquiv Q Q 2).map_zero
  have hm : Ext.chgUniv.{1} alphaSquare = Ext.chgUniv.{1} (0 : Ext.{0} Q Q 2) := by
    rw [hzero, ← largerAlphaSquare_eq_chgUniv]
    exact h
  exact alphaSquare_nonzero (Ext.chgUniv.injective hm)

private lemma same_raw_sourceClass_larger_chart :
    (I.extEquivCohomologyClass.{1, 0, 1}).symm sourceClass = largerAlpha := by
  have h := I.extEquivCohomologyClass_symm_sizeEquiv.{1, 0, 1, 0, 1}
    (X := Q) sourceClass
  change Ext.sizeEquiv Q Q 1
      ((I.extEquivCohomologyClass.{0, 0, 1}).symm sourceClass) =
        (I.extEquivCohomologyClass.{1, 0, 1}).symm sourceClass at h
  rw [sourceClass_ext, Ext.sizeEquiv_apply_eq_chgUniv] at h
  exact h.symm

private lemma same_raw_product_larger_chart :
    (I.extEquivCohomologyClass.{1, 0, 1}).symm productClass = largerAlphaSquare := by
  have h := I.cohomologyClassProduct_ext.{1, 0, 1} I sourceClass sourceClass
    (by decide : 1 + 1 = 2)
  change (I.extEquivCohomologyClass.{1, 0, 1}).symm productClass =
      ((I.extEquivCohomologyClass.{1, 0, 1}).symm sourceClass).comp
        ((I.extEquivCohomologyClass.{1, 0, 1}).symm sourceClass) rfl at h
  rw [same_raw_sourceClass_larger_chart] at h
  exact h

example : largerAlphaSquare ≠ 0 := largerAlphaSquare_nonzero

example : largerAlphaSquare = Ext.chgUniv.{1} alphaSquare :=
  largerAlphaSquare_eq_chgUniv

example : (I.extEquivCohomologyClass.{1, 0, 1}).symm productClass = largerAlphaSquare :=
  same_raw_product_larger_chart

end LargerCarrier

example : S.ShortExact := row_shortExact

example : ¬ ∃ s : Free ⟶ Q, inclusion ≫ s = 𝟙 Q := no_retraction

example : alpha ≠ 0 := alpha_nonzero

example : alphaSquare ≠ 0 := alphaSquare_nonzero

example : sourceClass ≠ 0 := sourceClass_nonzero

example : I.extEquivCohomologyClass.symm sourceClass = alpha := sourceClass_ext

example : productClass = CohomologyClass.mk productCocycle := productClass_representative

example : I.extEquivCohomologyClass.symm productClass = alphaSquare := productClass_ext

example : productClass ≠ 0 := productClass_nonzero

example : rawProductComponent =
    ((f₃ ≫ (I.cochainComplexXIso 1 1 rfl).inv) ≫
      liftedCocycle.val.v 1 2 rfl) ≫ (I.cochainComplexXIso 2 2 rfl).hom :=
  rawProductComponent_formula

example : rawProductValue ≠ 0 := rawProductValue_nonzero

example : (2 : R) • rawProductValue = 0 := rawProductValue_two_smul_zero

example (n : ℕ) : positivePower n ≠ 0 := positivePower_nonzero n

example (n : ℕ) : rawPositivePower n ≠ 0 := rawPositivePower_nonzero n

example : I.cohomologyClassProduct I (CohomologyClass.mk (Cocycle.ofHom I.ι'))
    sourceClass (zero_add 1) = sourceClass :=
  I.cohomologyClassProduct_augmentation_left I sourceClass

example : I.cohomologyClassProduct I sourceClass
    (CohomologyClass.mk (Cocycle.ofHom I.ι')) (add_zero 1) = sourceClass :=
  I.cohomologyClassProduct_augmentation_right sourceClass

example : I.cohomologyClassProduct I productClass sourceClass (by decide : (2 : ℤ) + 1 = 3) =
    I.cohomologyClassProduct I sourceClass productClass (by decide : (1 : ℤ) + 2 = 3) := by
  simpa only [productClass] using I.cohomologyClassProduct_assoc I I
    sourceClass sourceClass sourceClass (a := 1) (b := 1) (c := 1)
    (ab := 2) (bc := 2) (abc := 3) rfl rfl (by decide)

example : I.cohomologyClassProduct I ((2 : R) • sourceClass) sourceClass rfl =
    (2 : R) • productClass :=
  I.cohomologyClassProduct_smul_left I (2 : R) sourceClass sourceClass rfl

example : I.cohomologyClassProduct I sourceClass ((2 : R) • sourceClass) rfl =
    (2 : R) • productClass :=
  I.cohomologyClassProduct_smul_right I (2 : R) sourceClass sourceClass rfl

end InjectiveCocycleProductZModFourTests
