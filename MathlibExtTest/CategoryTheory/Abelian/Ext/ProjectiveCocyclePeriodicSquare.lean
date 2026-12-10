/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Abelian.Ext.ProjectiveTailComposition
import MathlibExt.CategoryTheory.Abelian.Ext.ProjectiveLinearComposition
import MathlibExt.Algebra.Homology.DerivedTensor.ScalarPeriodicResolution
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Data.ZMod.Basic

/-!
# A nonflat periodic cocycle square and an actual negative lift component

The regular rank-one resolution with differential two over R4 resolves
R2. Its ordinary degree-one tail consists of identity maps. The signed
Hom-complex lift has alternating components; the odd component sends one
to minus one in R4, which differs from one there.

The universal integer formula computes the product of the two actual
degree-one Ext cocycles as the negative degree-two cocycle. The R2 output
identifies that negative with itself, while the R4 lift component retains
the sign. Native extMk's coboundary criterion proves the degree-two class
nonzero. Coefficient inclusion and projection test the new product
naturality on the actual nonzero class.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CochainComplex HomComplex
open CategoryTheory.ProjectiveResolution CategoryTheory.Abelian
open ModuleCat.DerivedTensor

namespace MathlibExtTest.Ext.ProjectiveCocyclePeriodicSquare

private abbrev R := ZMod 4
private abbrev C := ModuleCat.{0} R
private def reduction : R →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
private instance coefficientModule : Module R (ZMod 2) := Module.compHom (ZMod 2) reduction
private abbrev M : C := ModuleCat.of R (ZMod 2)
private abbrev U : C := ModuleCat.of R R
private abbrev V : C := M ⊞ M

private def reductionLinear : R →ₗ[R] ZMod 2 where
  toFun := reduction
  map_add' := map_add reduction
  map_smul' a x := by
    change reduction (a * x) = reduction a * reduction x
    exact map_mul reduction a x

private def augmentation : U ⟶ M := ModuleCat.ofHom reductionLinear
private lemma scalar_square_zero : (2 : R) * 2 = 0 := by decide
private lemma reduction_two : reduction (2 : R) = 0 := by decide

private lemma augmentation_zero : scalarPeriodicMap (2 : R) ≫ augmentation = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change reduction (2 * x) = 0
  rw [map_mul, reduction_two, zero_mul]

private lemma augmentation_surjective : Function.Surjective augmentation.hom :=
  ZMod.castHom_surjective (by decide : 2 ∣ 4)

private lemma augmentation_exact : ∀ x : R, augmentation.hom x = 0 → ∃ y : R, 2 * y = x :=
  by decide

private lemma scalar_exact : ∀ x : R, 2 * x = 0 → ∃ y : R, 2 * y = x := by decide

private def P : ProjectiveResolution M :=
  scalarPeriodicResolution (2 : R) scalar_square_zero augmentation augmentation_zero
    augmentation_surjective augmentation_exact scalar_exact

private lemma P_d (n : ℕ) : P.complex.d (n + 1) n = scalarPeriodicMap (2 : R) :=
  scalarPeriodicComplex_d (2 : R) scalar_square_zero n

private lemma P_π_zero : P.π.f 0 = augmentation :=
  scalarPeriodicAugmentation_f_zero (2 : R) scalar_square_zero augmentation augmentation_zero

private lemma two_coefficient_zero (x : M) : (2 : R) • x = 0 := by
  change reduction (2 : R) * x = 0
  rw [reduction_two, zero_mul]

private lemma coefficient_not_flat : ¬ Module.Flat R M :=
  not_flat_of_scalar_periodic (2 : R) scalar_exact M two_coefficient_zero

private def coefficient (n : ℕ) : P.complex.X n ⟶ M := augmentation

private lemma coefficient_closed (n : ℕ) : P.complex.d (n + 1) n ≫ coefficient n = 0 := by
  rw [P_d]
  exact augmentation_zero

private def alpha (n : ℕ) : Ext M M n :=
  P.extMk (coefficient n) (n + 1) rfl (coefficient_closed n)

private def beta (n : ℕ) : Cocycle P.cochainComplex ((singleFunctor C 0).obj M) (n : ℤ) :=
  Cocycle.toSingleMk ((P.cochainComplexXIso (-n) n rfl).hom ≫ coefficient n)
    (by simp) (-(n + 1)) (by omega)
    (by simp [P.cochainComplex_d _ _ _ _ rfl rfl, Category.assoc, coefficient_closed])

private lemma from_beta (n : ℕ) : P.fromCocycle (beta n) = alpha n :=
  P.fromCocycle_toSingleMk (coefficient n) (coefficient_closed n)

private def ordinaryTail : P.UnsignedTail P 1 where
  map _ := 𝟙 U
  comm n := by
    rw [Category.id_comp, Category.comp_id, P_d n, P_d (1 + n)]

private def signedTail : P.SignedTail P 1 := ordinaryTail.signed

private lemma odd_component_value : (signedTail.map 1).hom (1 : R) = (-1 : R) := by
  rw [UnsignedTail.signed_one_map_one]
  rfl

private lemma odd_component_is_not_identity : signedTail.map 1 ≠ 𝟙 U := by
  intro h
  have hv := ConcreteCategory.congr_hom h (1 : R)
  rw [odd_component_value] at hv
  exact (by decide : (-1 : R) ≠ 1) hv

private lemma augmented_lift_class :
    CohomologyClass.mk (signedTail.toCocycle.postcomp P.π') = CohomologyClass.mk (beta 1) := by
  apply (P.extEquivCohomologyClass (Y := M) (n := 1)).symm.injective
  change P.fromCocycle (signedTail.toCocycle.postcomp P.π') = P.fromCocycle (beta 1)
  rw [SignedTail.fromCocycle_postcomp_π', from_beta]
  simp only [signedTail, UnsignedTail.signed_map_zero, ordinaryTail, Category.id_comp, P_π_zero]
  rfl

private def actualLift : P.CocycleLift P (beta 1) where
  cocycle := signedTail.toCocycle
  augmentation_class := augmented_lift_class

private lemma actual_lift_tail_component :
    actualLift.cocycle.val.v (-2) (-1) rfl =
      (P.cochainComplexXIso (-2) 2 rfl).hom ≫
        (-(𝟙 U)) ≫ (P.cochainComplexXIso (-1) 1 rfl).inv := by
  rw [SignedTail.toCocycle_v, UnsignedTail.signed_one_map_one]
  rfl

private lemma alpha_succ_ne_zero (n : ℕ) : alpha (n + 1) ≠ 0 := by
  intro h
  obtain ⟨g, hg⟩ := (P.extMk_eq_zero_iff (coefficient (n + 1)) (n + 2) rfl
    (coefficient_closed (n + 1)) n rfl).mp h
  have hx := ConcreteCategory.congr_hom hg (1 : R)
  simp only [ModuleCat.comp_apply, P_d, scalarPeriodicMap_apply, mul_one] at hx
  have hone : (coefficient (n + 1)).hom (1 : R) = (1 : M) := map_one reduction
  rw [hone] at hx
  have hzero : g.hom (2 : R) = 0 := by
    calc
      g.hom (2 : R) = g.hom ((2 : R) • (1 : R)) := by rw [smul_eq_mul, mul_one]
      _ = (2 : R) • g.hom (1 : R) := g.hom.map_smul _ _
      _ = 0 := two_coefficient_zero _
  exact (by decide : (1 : ZMod 2) ≠ 0) (hx.symm.trans hzero)

private lemma coefficient_neg (n : ℕ) : -(coefficient n) = coefficient n := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change -(reduction x) = reduction x
  exact (by decide : ∀ z : ZMod 2, -z = z) (reduction x)

private lemma alpha_neg (n : ℕ) : -(alpha n) = alpha n := by
  rw [alpha, P.neg_extMk, coefficient_neg]

private lemma square_signed : (alpha 1).comp (alpha 1) rfl = -(alpha 2) := by
  have h := ordinaryTail.extMk_comp_one_one (coefficient 1) (coefficient_closed 1)
  simpa only [ordinaryTail, Category.id_comp, P_π_zero, coefficient, alpha] using h

private lemma square_value : (alpha 1).comp (alpha 1) rfl = alpha 2 :=
  square_signed.trans (alpha_neg 2)

private lemma square_ne_zero : (alpha 1).comp (alpha 1) rfl ≠ 0 := by
  rw [square_value]
  exact alpha_succ_ne_zero 1

private lemma productOfActualLift_value : P.productOfLift P actualLift (beta 1) rfl = alpha 2 := by
  rw [P.productOfLift_eq_comp P actualLift (beta 1) rfl, from_beta, from_beta, square_value]

private lemma productOfChosenLift_value :
    P.productOfCocycles P (beta 1) (beta 1) rfl = alpha 2 := by
  rw [productOfCocycles_eq_comp, from_beta, from_beta, square_value]

private def betaToBiproduct : Cocycle P.cochainComplex ((singleFunctor C 0).obj V) 1 :=
  (beta 1).postcomp ((singleFunctor C 0).map biprod.inl)

private def biproductProduct : Ext M V 2 :=
  P.productOfCocycles P (beta 1) betaToBiproduct rfl

private lemma biproductProduct_detector :
    biproductProduct.comp (Ext.mk₀ biprod.fst) (add_zero 2) = alpha 2 := by
  rw [biproductProduct, betaToBiproduct, productOfCocycles_postcomp,
    productOfChosenLift_value]
  simp only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
    biprod.inl_fst, Ext.comp_mk₀_id]

private lemma biproductProduct_ne_zero : biproductProduct ≠ 0 := by
  intro h
  have hz := biproductProduct_detector
  rw [h, Ext.zero_comp] at hz
  exact alpha_succ_ne_zero 1 hz.symm

private def betaToSecond : Cocycle P.cochainComplex ((singleFunctor C 0).obj V) 1 :=
  (beta 1).postcomp ((singleFunctor C 0).map biprod.inr)

private def secondProduct : Ext M V 2 := P.productOfCocycles P (beta 1) betaToSecond rfl

private lemma firstProduct_value : biproductProduct = (alpha 2).comp (Ext.mk₀ biprod.inl)
    (add_zero 2) := by
  rw [biproductProduct, betaToBiproduct, productOfCocycles_postcomp, productOfChosenLift_value]

private lemma secondProduct_value : secondProduct = (alpha 2).comp (Ext.mk₀ biprod.inr)
    (add_zero 2) := by
  rw [secondProduct, betaToSecond, productOfCocycles_postcomp, productOfChosenLift_value]

private def upper : V ⟶ V := biprod.snd ≫ biprod.inl
private def lower : V ⟶ V := biprod.fst ≫ biprod.inr

private lemma upper_first : biproductProduct.comp (Ext.mk₀ upper) (add_zero 2) = 0 := by
  simp only [firstProduct_value, upper, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀, Category.assoc, biprod.inl_snd, Category.zero_comp,
    Ext.mk₀_zero, Ext.comp_zero]

private lemma lower_first : biproductProduct.comp (Ext.mk₀ lower) (add_zero 2) =
    secondProduct := by
  simp only [firstProduct_value, secondProduct_value, lower,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Category.assoc,
    biprod.inl_fst, Category.id_comp]

private lemma upper_second : secondProduct.comp (Ext.mk₀ upper) (add_zero 2) =
    biproductProduct := by
  simp only [firstProduct_value, secondProduct_value, upper,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Category.assoc,
    biprod.inr_snd, Category.id_comp]

private def cocycleRoute (g : V ⟶ V) : Ext M V 2 :=
  P.productOfCocycles P (beta 1) (betaToBiproduct.postcomp ((singleFunctor C 0).map g)) rfl

private lemma cocycleRoute_value (g : V ⟶ V) :
    cocycleRoute g = biproductProduct.comp (Ext.mk₀ g) (add_zero 2) :=
  P.productOfCocycles_postcomp P (beta 1) betaToBiproduct g rfl

private lemma upper_lower_route : cocycleRoute (upper ≫ lower) = 0 := by
  rw [cocycleRoute_value, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero,
    upper_first, Ext.zero_comp]

private lemma lower_upper_route : cocycleRoute (lower ≫ upper) = biproductProduct := by
  rw [cocycleRoute_value, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero,
    lower_first, upper_second]

private lemma upper_nonzero : upper ≠ 0 := by
  intro h
  have hz := upper_second
  rw [h, Ext.mk₀_zero, Ext.comp_zero] at hz
  exact biproductProduct_ne_zero hz.symm

private lemma cocycle_routes_distinct : cocycleRoute (upper ≫ lower) ≠
    cocycleRoute (lower ≫ upper) := by
  rw [upper_lower_route, lower_upper_route]
  exact Ne.symm biproductProduct_ne_zero

private def linearClosedOne : (((P.linearYonedaComplex R M).sc 1).g.hom).ker :=
  P.linearYonedaCocycleMk R M 1 (coefficient 1) (coefficient_closed 1)

private lemma linearProduct_value : P.linearCocycleProduct R P linearClosedOne linearClosedOne rfl =
    alpha 2 := by
  rw [linearCocycleProduct_eq_native]
  change (alpha 1).comp (alpha 1) rfl = alpha 2
  exact square_value

example : ¬ Module.Flat R M := coefficient_not_flat

example : (signedTail.map 0).hom (1 : R) = 1 := by
  rw [UnsignedTail.signed_map_zero]
  rfl

example : (signedTail.map 1).hom (1 : R) = -1 ∧ signedTail.map 1 ≠ 𝟙 U :=
  ⟨odd_component_value, odd_component_is_not_identity⟩

example : actualLift.cocycle.val.v (-2) (-1) rfl =
    (P.cochainComplexXIso (-2) 2 rfl).hom ≫
      (-(𝟙 U)) ≫ (P.cochainComplexXIso (-1) 1 rfl).inv := actual_lift_tail_component

example : alpha 1 ≠ 0 ∧ alpha 2 ≠ 0 := ⟨alpha_succ_ne_zero 0, alpha_succ_ne_zero 1⟩

example : (alpha 1).comp (alpha 1) rfl = -(alpha 2) := square_signed

example : (alpha 1).comp (alpha 1) rfl = alpha 2 ∧ (alpha 1).comp (alpha 1) rfl ≠ 0 :=
  ⟨square_value, square_ne_zero⟩

example : P.productOfLift P actualLift (beta 1) rfl = alpha 2 := productOfActualLift_value

example : P.productOfCocycles P (beta 1) (beta 1) rfl = alpha 2 := productOfChosenLift_value

example : biproductProduct ≠ 0 ∧
    biproductProduct.comp (Ext.mk₀ biprod.fst) (add_zero 2) = alpha 2 :=
  ⟨biproductProduct_ne_zero, biproductProduct_detector⟩

example : P.linearCocycleProduct R P linearClosedOne linearClosedOne rfl = alpha 2 :=
  linearProduct_value

example : upper ≠ 0 ∧ biproductProduct.comp (Ext.mk₀ upper) (add_zero 2) = 0 :=
  ⟨upper_nonzero, upper_first⟩

example : cocycleRoute (upper ≫ lower) = 0 ∧
    cocycleRoute (lower ≫ upper) = biproductProduct := ⟨upper_lower_route, lower_upper_route⟩

example : cocycleRoute (upper ≫ lower) ≠ cocycleRoute (lower ≫ upper) := cocycle_routes_distinct

end MathlibExtTest.Ext.ProjectiveCocyclePeriodicSquare
