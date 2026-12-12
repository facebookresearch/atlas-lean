/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.LeftDerived.BalanceExactTargetFamily
public import MathlibExtTest.Algebra.Homology.BifunctorPartialExactnessZModFour
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.Tactic.NormNum

/-!+# An integer-scalar family of exact target balance

Integer scalar endomorphisms of scalar restriction form a functor from
the one-object category of the multiplicative integer monoid. Its two
derived-bifunctor diagrams and their canonical balance transformation
therefore retain identity and composition as well as balance naturality.

On the common-total class over the ring of order four, the identity arrow
has readout 1 and the doubling arrow has readout 2. Composing the doubling
arrow with itself gives readout 0. The naturality of the family balance
transformation gives the same doubled readout in the second variable.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open MathlibExtTest.BifunctorPartialExactnessZModFour

namespace MathlibExtTest.BalanceExactTargetFamilyZModFour

/-- Multiplicative integer scalars act by natural endomorphisms of exact restriction. -/
private def targets : SingleObj ℤ ⥤ (C ⥤ A) where
  obj _ := restriction
  map k := k • 𝟙 restriction
  map_id _ := by
    change (1 : ℤ) • 𝟙 restriction = 𝟙 restriction
    exact one_smul _ _
  map_comp f g := by
    change (g * f) • 𝟙 restriction = (f • 𝟙 restriction) ≫ (g • 𝟙 restriction)
    simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul,
      Category.id_comp, Category.comp_id, smul_smul]
    rw [mul_comm]

private instance (j : SingleObj ℤ) : (targets.obj j).Additive := by
  change restriction.Additive
  infer_instance

private instance (j : SingleObj ℤ) : PreservesFiniteLimits (targets.obj j) := by
  change PreservesFiniteLimits restriction
  infer_instance

private instance (j : SingleObj ℤ) : PreservesFiniteColimits (targets.obj j) := by
  change PreservesFiniteColimits restriction
  infer_instance

private abbrev j := SingleObj.star ℤ
private abbrev firstFamily := Functor.leftDerivedBalanceTargetFirstFamily sourceTensor targets 0
private abbrev secondFamily := Functor.leftDerivedBalanceTargetSecondFamily sourceTensor targets 0
private abbrev balanceFamily := Functor.leftDerivedBalanceTargetFamilyHom sourceTensor targets 0
private abbrev firstArrow (k : ℤ) :=
  ((firstFamily.map (k : j ⟶ j)).app unitModule).app unitModule
private abbrev secondArrow (k : ℤ) :=
  ((secondFamily.map (k : j ⟶ j)).app unitModule).app unitModule

/-- The identity law of the family gives the original first-derived identity map. -/
private theorem first_one : firstArrow 1 = 𝟙 _ := by
  have h := congrArg (fun α => (α.app unitModule).app unitModule) (firstFamily.map_id j)
  simpa only [NatTrans.id_app] using h

/-- Native additivity identifies the coefficient map of doubling with twice the identity. -/
private theorem derived_two (G : C ⥤ C) [G.Additive] :
    (NatTrans.leftDerived (Functor.whiskerLeft G ((2 : ℤ) • 𝟙 restriction)) 0).app unitModule =
      (2 : ℤ) • 𝟙 (((G ⋙ restriction).leftDerived 0).obj unitModule) := by
  have h : Functor.whiskerLeft G ((2 : ℤ) • 𝟙 restriction) =
      𝟙 (G ⋙ restriction) + 𝟙 (G ⋙ restriction) := by
    apply NatTrans.ext
    funext X
    change (2 : ℤ) • 𝟙 (restriction.obj (G.obj X)) = 𝟙 _ + 𝟙 _
    rw [show (2 : ℤ) = 1 + 1 by rfl, add_smul, one_smul]
  simp only [h, NatTrans.leftDerived_add, NatTrans.leftDerived_id,
    NatTrans.app_add, NatTrans.id_app]
  rw [show (2 : ℤ) = 1 + 1 by rfl, add_smul, one_smul]

private theorem first_two : firstArrow 2 = (2 : ℤ) • 𝟙 _ :=
  derived_two (sourceTensor.flip.obj unitModule)

private theorem second_two : secondArrow 2 = (2 : ℤ) • 𝟙 _ :=
  derived_two (sourceTensor.obj unitModule)

/-- The family balance component retains the supplied-resolution comparison. -/
private theorem balance_component :
    (((balanceFamily.app j).app unitModule).app unitModule) = balance.hom :=
  congrArg (fun e => e.hom)
    (Functor.leftDerivedBalanceObjectIso_eq_of_resolutions transported P P 0)

/-- The doubling-arrow square follows from naturality of the whole family transformation. -/
private theorem two_square : firstArrow 2 ≫ balance.hom = balance.hom ≫ secondArrow 2 := by
  have h := congrArg (fun α => (α.app unitModule).app unitModule)
    (balanceFamily.naturality (2 : j ⟶ j))
  simpa only [NatTrans.comp_app, balance_component] using h

private theorem first_two_class : (firstArrow 2).hom firstClass = firstDoubledClass := by
  rw [first_two]
  change (2 : ℤ) • firstClass = firstDoubledClass
  simp only [firstClass, firstDoubledClass, doubledCommonClass_eq_two_smul, map_zsmul]

private theorem second_two_class : (secondArrow 2).hom secondClass = secondDoubledClass := by
  rw [second_two]
  change (2 : ℤ) • secondClass = secondDoubledClass
  simp only [secondClass, secondDoubledClass, doubledCommonClass_eq_two_smul, map_zsmul]

example : firstReadout.hom ((firstArrow 1).hom firstClass) = 1 ∧
    firstReadout.hom ((firstArrow 2).hom firstClass) = 2 := by
  rw [first_one, ModuleCat.hom_id, LinearMap.id_apply, firstClass_read,
    first_two_class, firstDoubledClass_read]
  exact ⟨rfl, rfl⟩

example : secondReadout.hom (balance.hom.hom ((firstArrow 2).hom firstClass)) = 2 := by
  have h := ConcreteCategory.congr_hom two_square firstClass
  change balance.hom.hom ((firstArrow 2).hom firstClass) =
    (secondArrow 2).hom (balance.hom.hom firstClass) at h
  rw [h, balanced_commonClass, second_two_class, secondDoubledClass_read]

example : firstReadout.hom ((firstArrow 4).hom firstClass) = 0 := by
  have h := congrArg (fun α => (α.app unitModule).app unitModule)
    (firstFamily.map_comp (2 : j ⟶ j) (2 : j ⟶ j))
  change firstArrow 4 = firstArrow 2 ≫ firstArrow 2 at h
  rw [h]
  simp only [first_two]
  change firstReadout.hom ((2 : ℤ) • ((2 : ℤ) • firstClass)) = 0
  rw [map_zsmul, map_zsmul, firstClass_read]
  norm_num [zsmul_eq_mul]

end MathlibExtTest.BalanceExactTargetFamilyZModFour
