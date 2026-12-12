/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.LeftDerived.BalanceExactTargetNaturality
public import MathlibExtTest.Algebra.Homology.BifunctorPartialExactnessZModFour
public import Mathlib.Tactic.NormNum

/-!
# A noninvertible coefficient transformation of exact target balance

The original common-total class over the ring of order four and its double
are acted on by the natural transformation 2·id of exact scalar restriction.
Its native partial-derived coefficient maps give both original doubled
classes, with readouts 2. The general coefficient-naturality square retains
the original balance map. The target transformation is not invertible:
its component at the unit module kills the nonzero element 2.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open MathlibExtTest.BifunctorPartialExactnessZModFour

namespace MathlibExtTest.BalanceExactTargetCoefficientsZModFour

/-- Coefficient doubling is an actual natural transformation of exact restriction. -/
private def τ : restriction ⟶ restriction where
  app X := (2 : ℤ) • 𝟙 (restriction.obj X)
  naturality {X Y} f := by
    simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp,
      Category.comp_id, Category.id_comp]

/-- Main's coefficient square makes doubling act by 2 on the partial derivation. -/
private theorem derived_coefficient_two (G : C ⥤ C) [G.Additive] :
    (NatTrans.leftDerived (Functor.whiskerLeft G τ) 0).app unitModule =
      (2 : ℤ) • 𝟙 (((G ⋙ restriction).leftDerived 0).obj unitModule) := by
  let c := (G.leftDerivedCompIsoOfPreservesHomology restriction 0).app unitModule
  have h := congrArg (fun α => α.app unitModule)
    (Functor.leftDerivedCompIsoOfPreservesHomology_hom_naturality_postcomposition G τ 0)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app] at h
  apply (cancel_epi c.hom).mp
  rw [← h]
  simp only [τ, Preadditive.comp_zsmul, Preadditive.zsmul_comp,
    Category.comp_id, Category.id_comp]

private abbrev firstCoefficient :=
  (NatTrans.leftDerived (Functor.whiskerLeft (sourceTensor.flip.obj unitModule) τ) 0).app unitModule

private abbrev secondCoefficient :=
  (NatTrans.leftDerived (Functor.whiskerLeft (sourceTensor.obj unitModule) τ) 0).app unitModule

/-- The first native coefficient map doubles the original common-total class. -/
private theorem firstCoefficient_class :
    firstCoefficient.hom firstClass = firstDoubledClass := by
  rw [derived_coefficient_two]
  change (2 : ℤ) • firstClass = firstDoubledClass
  simp only [firstClass, firstDoubledClass, doubledCommonClass_eq_two_smul, map_zsmul]

/-- The second native coefficient map gives the original second doubled class. -/
private theorem secondCoefficient_class :
    secondCoefficient.hom secondClass = secondDoubledClass := by
  rw [derived_coefficient_two]
  change (2 : ℤ) • secondClass = secondDoubledClass
  simp only [secondClass, secondDoubledClass, doubledCommonClass_eq_two_smul, map_zsmul]

/-- The actual coefficient maps commute with the original balance comparison. -/
private theorem coefficient_balance_square :
    firstCoefficient ≫ balance.hom = balance.hom ≫ secondCoefficient := by
  have h := Functor.leftDerivedBalanceObjectIso_exact_target_naturality
    sourceTensor restriction restriction τ unitModule unitModule 0
  rw [Functor.leftDerivedBalanceObjectIso_eq_of_resolutions transported P P 0] at h
  exact h

example : firstReadout.hom (firstCoefficient.hom firstClass) = 2 ∧
    secondReadout.hom (secondCoefficient.hom secondClass) = 2 := by
  rw [firstCoefficient_class, secondCoefficient_class,
    firstDoubledClass_read, secondDoubledClass_read]
  exact ⟨rfl, rfl⟩

example : firstCoefficient.hom firstClass ≠ firstClass := by
  intro h
  have h' := congrArg firstReadout.hom h
  rw [firstCoefficient_class, firstDoubledClass_read, firstClass_read] at h'
  norm_num at h'

example : secondReadout.hom (balance.hom.hom (firstCoefficient.hom firstClass)) = 2 := by
  have h := congrArg (fun f => f.hom firstClass) coefficient_balance_square
  change balance.hom.hom (firstCoefficient.hom firstClass) =
    secondCoefficient.hom (balance.hom.hom firstClass) at h
  rw [h, balanced_commonClass, secondCoefficient_class, secondDoubledClass_read]

example : ¬ IsIso τ := by
  intro hτ
  letI : IsIso τ := hτ
  let e := asIso (τ.app unitModule)
  have hz : e.hom.hom (2 : R) = 0 := by
    change (2 : ℤ) • (2 : R) = 0
    rw [show (2 : ℤ) = 1 + 1 by rfl, add_zsmul, one_zsmul]
    norm_num
  have h := congrArg (fun f => f.hom (2 : R)) e.hom_inv_id
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
    LinearMap.id_apply, hz, map_zero] at h
  norm_num at h

end MathlibExtTest.BalanceExactTargetCoefficientsZModFour
