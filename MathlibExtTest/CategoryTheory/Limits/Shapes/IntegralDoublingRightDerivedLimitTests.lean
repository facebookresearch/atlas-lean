/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.CategoryTheory.Limits.Shapes.IntegralDoublingCofreeHomologyTests
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialDerivedLimOneNaturality
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Category.ModuleCat.AB

/-!
# Original order-three classes in the derived limit of integral doubling

The chosen native first right-derived limit is compared with the original
lim-one cokernel by the computed cofree comparison. The alternating tuple
therefore gives a nonzero class of exact order three in R¹lim itself.

The original quotient reader agrees with the cofree product inverse and
the unit-normalized native connecting map. Its evaluation on the chosen
tuple is also the image of the original cofree-limit H¹ class. All higher
right-derived limits vanish by the earned cofree acyclicity theorem.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

namespace MathlibExtTest.IntegralDoublingRightDerivedLimit

abbrev IntegralModules := ModuleCat.{0} ℤ

abbrev inverseLimit : (ℕᵒᵖ ⥤ IntegralModules) ⥤ IntegralModules :=
  lim (J := ℕᵒᵖ) (C := IntegralModules)

abbrev firstDerivedLimit : IntegralModules :=
  (inverseLimit.rightDerived 1).obj IntegralDoublingLimOne.tower

/-- The actual component of the original derived-limit/lim-one natural isomorphism. -/
abbrev firstDerivedLimitChart :
    firstDerivedLimit ≅ sequentialLimOne IntegralDoublingLimOne.tower :=
  (sequentialRightDerivedOneNatIsoLimOne IntegralModules).app IntegralDoublingLimOne.tower

/-- The alternating original cokernel class, transported into the chosen native R¹lim. -/
def originalDerivedClass : firstDerivedLimit :=
  firstDerivedLimitChart.inv.hom IntegralDoublingLimOne.alternatingClass

/-- The component reader recovers the same original quotient class. -/
theorem originalDerivedClass_readout :
    firstDerivedLimitChart.hom.hom originalDerivedClass =
      IntegralDoublingLimOne.alternatingClass := by
  have h := congrArg
    (fun f : sequentialLimOne IntegralDoublingLimOne.tower ⟶
        sequentialLimOne IntegralDoublingLimOne.tower =>
      f.hom IntegralDoublingLimOne.alternatingClass) firstDerivedLimitChart.inv_hom_id
  simpa only [originalDerivedClass, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_id, LinearMap.id_apply] using h

/-- Native R¹lim is nonzero on the literal integral doubling sequence. -/
theorem originalDerivedClass_ne_zero : originalDerivedClass ≠ 0 := by
  intro hz
  apply IntegralDoublingLimOne.alternatingClass_ne_zero
  calc
    IntegralDoublingLimOne.alternatingClass =
        firstDerivedLimitChart.hom.hom originalDerivedClass := originalDerivedClass_readout.symm
    _ = 0 := by rw [hz, map_zero]

/-- The original periodic boundary gives its actual annihilator in R¹lim. -/
theorem originalDerivedClass_three : (3 : ℕ) • originalDerivedClass = 0 := by
  calc
    (3 : ℕ) • originalDerivedClass = firstDerivedLimitChart.inv.hom
        ((3 : ℕ) • IntegralDoublingLimOne.alternatingClass) :=
      (firstDerivedLimitChart.inv.hom.map_nsmul IntegralDoublingLimOne.alternatingClass 3).symm
    _ = 0 := by rw [IntegralDoublingLimOne.alternatingClass_three, map_zero]

theorem originalDerivedClass_order : addOrderOf originalDerivedClass = 3 := by
  have hd : addOrderOf originalDerivedClass ∣ 3 :=
    addOrderOf_dvd_of_nsmul_eq_zero originalDerivedClass_three
  rcases (show Nat.Prime 3 by decide).eq_one_or_self_of_dvd
      (addOrderOf originalDerivedClass) hd with h | h
  · exact False.elim (originalDerivedClass_ne_zero (AddMonoid.addOrderOf_eq_one_iff.mp h))
  · exact h

/-- The chosen native R¹lim object itself is nonzero, detected by the original class. -/
theorem firstDerivedLimit_not_isZero : ¬ IsZero firstDerivedLimit := by
  intro hz
  letI : Subsingleton firstDerivedLimit := ModuleCat.subsingleton_of_isZero hz
  exact originalDerivedClass_ne_zero (Subsingleton.elim _ _)

/-- The native quotient, without replacing its target by an assumed derived model. -/
def originalQuotientReader : IntegralDoublingLimOne.product ⟶ firstDerivedLimit :=
  sequentialLimOneπ IntegralDoublingLimOne.tower ≫ firstDerivedLimitChart.inv

/-- The SAME original quotient reader is the earned unit-normalized cofree boundary. -/
theorem originalQuotientReader_connecting :
    originalQuotientReader =
      (sequentialCofreeSecondLimitProductIso IntegralModules IntegralDoublingLimOne.tower).inv ≫
        sequentialCofreeDerivedConnecting IntegralModules IntegralDoublingLimOne.tower :=
  sequentialLimOneπ_comp_rightDerivedOneIso_inv IntegralModules IntegralDoublingLimOne.tower

def originalDerivedClassMap : IntegralDoublingLimOne.Z ⟶ firstDerivedLimit :=
  IntegralDoublingLimOne.rMap ≫ originalQuotientReader

theorem originalDerivedClassMap_one :
    originalDerivedClassMap.hom (1 : ℤ) = originalDerivedClass := rfl

/-- Evaluation of the native connecting map uses the actual inverse cofree product chart. -/
def originalCofreePreimage :
    limit ((sequentialCofreeSecondFunctor IntegralModules).obj IntegralDoublingLimOne.tower) :=
  (sequentialCofreeSecondLimitProductIso IntegralModules IntegralDoublingLimOne.tower).inv.hom
    IntegralDoublingLimOne.representative

theorem originalDerivedClass_connecting :
    (sequentialCofreeDerivedConnecting IntegralModules IntegralDoublingLimOne.tower).hom
      originalCofreePreimage = originalDerivedClass := by
  have h := congrArg
    (fun f : IntegralDoublingLimOne.product ⟶ firstDerivedLimit =>
      f.hom IntegralDoublingLimOne.representative) originalQuotientReader_connecting
  change originalDerivedClass =
    (sequentialCofreeDerivedConnecting IntegralModules IntegralDoublingLimOne.tower).hom
      originalCofreePreimage at h
  exact h.symm

abbrev originalCofreeResolution : ShortComplex (ℕᵒᵖ ⥤ IntegralModules) :=
  sequentialCofreeResolution IntegralModules IntegralDoublingLimOne.tower

/-- The ORIGINAL degree-zero derived unit is applied before the native connecting map. -/
def originalUnitClass : (inverseLimit.rightDerived 0).obj originalCofreeResolution.X₃ :=
  (inverseLimit.toRightDerivedZero.app originalCofreeResolution.X₃).hom originalCofreePreimage

/-- This is the original cofree short-exact connecting map, with its actual unit input. -/
theorem originalUnitClass_connecting :
    (RDdelta inverseLimit 0 originalCofreeResolution
      (sequentialCofreeResolution_shortExact IntegralModules IntegralDoublingLimOne.tower)
      (injectiveResolution originalCofreeResolution.X₁)
      (injectiveResolution originalCofreeResolution.X₃)).hom originalUnitClass =
        originalDerivedClass := by
  change (sequentialCofreeDerivedConnecting IntegralModules IntegralDoublingLimOne.tower).hom
    originalCofreePreimage = originalDerivedClass
  exact originalDerivedClass_connecting

theorem originalUnitClass_ne_zero : originalUnitClass ≠ 0 := by
  intro hz
  apply originalDerivedClass_ne_zero
  rw [← originalUnitClass_connecting, hz, map_zero]

/-- The two computed charts compare original cofree-limit H¹ with the chosen native R¹lim. -/
abbrev originalHomologyToDerivedIso :
    IntegralDoublingCofreeHomology.firstHomology ≅ firstDerivedLimit :=
  IntegralDoublingCofreeHomology.firstHomologyChart ≪≫ firstDerivedLimitChart.symm

/-- The original cofree-limit class and the chosen R¹lim class are the SAME quotient readout. -/
theorem originalHomologyToDerivedIso_class :
    originalHomologyToDerivedIso.hom.hom
      IntegralDoublingCofreeHomology.originalHomologyClass = originalDerivedClass := by
  change firstDerivedLimitChart.inv.hom
    (IntegralDoublingCofreeHomology.firstHomologyChart.hom.hom
      IntegralDoublingCofreeHomology.originalHomologyClass) = originalDerivedClass
  rw [IntegralDoublingCofreeHomology.originalHomologyClass_readout]

/-- The product-to-H¹ map followed by these charts is the ORIGINAL derived quotient reader. -/
theorem originalHomologyToDerivedIso_product :
    IntegralDoublingCofreeHomology.productToFirstHomology ≫
      originalHomologyToDerivedIso.hom = originalQuotientReader := by
  simpa only [originalHomologyToDerivedIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    originalQuotientReader] using congrArg
      (fun f : IntegralDoublingLimOne.product ⟶ sequentialLimOne IntegralDoublingLimOne.tower =>
        f ≫ firstDerivedLimitChart.inv)
      IntegralDoublingCofreeHomology.productToFirstHomology_readout

/-- Every higher right-derived inverse limit of this sequence is a zero object. -/
theorem higher_rightDerivedLimit_zero (n : ℕ) :
    IsZero ((inverseLimit.rightDerived (n + 2)).obj IntegralDoublingLimOne.tower) :=
  sequential_isZero_rightDerived_add_two IntegralModules IntegralDoublingLimOne.tower n

end MathlibExtTest.IntegralDoublingRightDerivedLimit
