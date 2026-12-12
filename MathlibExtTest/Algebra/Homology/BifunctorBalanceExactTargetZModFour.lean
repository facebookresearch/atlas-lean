/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Algebra.Homology.BifunctorPartialExactnessZModFour
public import MathlibExt.CategoryTheory.Abelian.LeftDerived.BalanceExactPostcomposition

/-!
# Exact-target balance on the original ring-of-order-four classes

The same original common-total class and its double enter the native
postcomposition comparisons. The actual exact-target balance square gives
their balance before scalar restriction. The native degree-zero unit law
retains the two numeric readers `1` and `2`. A deliberately unmatched scalar
factor gives a noncommuting square, witnessed by those original values.

The native composition comparisons act on the same common-total
representatives. Coefficient scalar multiplication preserves the classes
and the two original numeric readers.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open MathlibExtTest.BifunctorPartialExactnessZModFour

namespace MathlibExtTest.BifunctorBalanceExactTargetZModFour

abbrev firstPost :
    restriction.obj (((sourceTensor.flip.obj unitModule).leftDerived 0).obj unitModule) ≅
      ((transported.flip.obj unitModule).leftDerived 0).obj unitModule :=
  ((sourceTensor.flip.obj unitModule).leftDerivedCompIsoOfPreservesHomology restriction 0).app
    unitModule

abbrev secondPost :
    restriction.obj (((sourceTensor.obj unitModule).leftDerived 0).obj unitModule) ≅
      ((transported.obj unitModule).leftDerived 0).obj unitModule :=
  ((sourceTensor.obj unitModule).leftDerivedCompIsoOfPreservesHomology restriction 0).app
    unitModule

abbrev originalBalance :=
  Functor.leftDerivedBalanceObjectIso sourceTensor unitModule unitModule 0

abbrev restrictedBalance := restriction.mapIso originalBalance

/-- The existing exact-target theorem acts on the two original resolution readers. -/
theorem target_balance_square :
    firstPost.hom ≫ balance.hom = restrictedBalance.hom ≫ secondPost.hom := by
  have h := Functor.leftDerivedBalanceObjectIso_exact_postcomposition
    sourceTensor restriction unitModule unitModule 0
  have hb : Functor.leftDerivedBalanceObjectIso transported unitModule unitModule 0 = balance :=
    Functor.leftDerivedBalanceObjectIso_eq_of_resolutions transported P P 0
  rw [hb] at h
  exact h

/-- The inverse native computing maps give the same square in the other coordinates. -/
theorem target_balance_square_inv :
    firstPost.inv ≫ restrictedBalance.hom = balance.hom ≫ secondPost.inv := by
  have h := congrArg (fun f => firstPost.inv ≫ f ≫ secondPost.inv) target_balance_square
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id]
    using h.symm

def restrictedFirstClass (x : total.homology 0) :=
  firstPost.inv.hom (firstReader.hom.hom x)

def restrictedSecondClass (x : total.homology 0) :=
  secondPost.inv.hom (secondReader.hom.hom x)

/-- Every class of the original common total has the proved exact-target balance. -/
theorem balanced_original_class (x : total.homology 0) :
    restrictedBalance.hom.hom (restrictedFirstClass x) = restrictedSecondClass x := by
  have h := ConcreteCategory.congr_hom target_balance_square_inv (firstReader.hom.hom x)
  have hr := ConcreteCategory.congr_hom
    (Functor.projectiveBifunctorLeftDerivedBalanceIso_reader transported P P 0) x
  change restrictedBalance.hom.hom (restrictedFirstClass x) =
    secondPost.inv.hom (balance.hom.hom (firstReader.hom.hom x)) at h
  rw [hr] at h
  exact h

def originalCoefficientReader : (sourceTensor.obj unitModule).obj unitModule ⟶ unitModule :=
  ModuleCat.ofHom coefficientIso.toLinearMap

def originalFirstReadout :
    ((sourceTensor.flip.obj unitModule).leftDerived 0).obj unitModule ⟶ unitModule :=
  (sourceTensor.flip.obj unitModule).fromLeftDerivedZero.app unitModule ≫
    originalCoefficientReader

def originalSecondReadout :
    ((sourceTensor.obj unitModule).leftDerived 0).obj unitModule ⟶ unitModule :=
  (sourceTensor.obj unitModule).fromLeftDerivedZero.app unitModule ≫ originalCoefficientReader

abbrev restrictedFirstReadout := restriction.map originalFirstReadout
abbrev restrictedSecondReadout := restriction.map originalSecondReadout

/-- The first postcomposition map retains the actual original augmentation reader. -/
theorem firstPost_original_unit : firstPost.inv ≫ restrictedFirstReadout = firstReadout := by
  have h := NatTrans.congr_app
    (Functor.leftDerivedCompIsoOfPreservesHomology_inv_fromLeftDerivedZero
      (sourceTensor.flip.obj unitModule) restriction) unitModule
  have h' := congrArg (fun f => f ≫ coefficientReader) h
  simpa only [firstPost, restrictedFirstReadout, originalFirstReadout, firstReadout,
    originalCoefficientReader, coefficientReader, Functor.map_comp, Category.assoc] using h'

/-- The second postcomposition map retains the same original augmentation reader. -/
theorem secondPost_original_unit : secondPost.inv ≫ restrictedSecondReadout = secondReadout := by
  have h := NatTrans.congr_app
    (Functor.leftDerivedCompIsoOfPreservesHomology_inv_fromLeftDerivedZero
      (sourceTensor.obj unitModule) restriction) unitModule
  have h' := congrArg (fun f => f ≫ coefficientReader) h
  simpa only [secondPost, restrictedSecondReadout, originalSecondReadout, secondReadout,
    originalCoefficientReader, coefficientReader, Functor.map_comp, Category.assoc] using h'

theorem restrictedFirstReadout_class (x : total.homology 0) :
    restrictedFirstReadout.hom (restrictedFirstClass x) =
      firstReadout.hom (firstReader.hom.hom x) :=
  ConcreteCategory.congr_hom firstPost_original_unit (firstReader.hom.hom x)

theorem restrictedSecondReadout_class (x : total.homology 0) :
    restrictedSecondReadout.hom (restrictedSecondClass x) =
      secondReadout.hom (secondReader.hom.hom x) :=
  ConcreteCategory.congr_hom secondPost_original_unit (secondReader.hom.hom x)

/-- Both pre-restriction derived readers keep the value of the original nonzero common class. -/
theorem original_class_readouts :
    restrictedFirstReadout.hom (restrictedFirstClass commonClass) = 1 ∧
      restrictedSecondReadout.hom (restrictedSecondClass commonClass) = 1 :=
  ⟨(restrictedFirstReadout_class commonClass).trans firstClass_read,
    (restrictedSecondReadout_class commonClass).trans secondClass_read⟩

/-- The original doubled class keeps its nonzero value on both sides of target transport. -/
theorem doubled_original_class_readouts :
    restrictedFirstReadout.hom (restrictedFirstClass doubledCommonClass) = 2 ∧
      restrictedSecondReadout.hom (restrictedSecondClass doubledCommonClass) = 2 :=
  ⟨(restrictedFirstReadout_class doubledCommonClass).trans firstDoubledClass_read,
    (restrictedSecondReadout_class doubledCommonClass).trans secondDoubledClass_read⟩

/-- An unmatched coefficient-two factor does not satisfy the exact-target balance square. -/
theorem mismatched_coefficient_square :
    firstPost.hom ≫ balance.hom ≠
      restrictedBalance.hom ≫ secondPost.hom ≫ (2 : ℤ) • 𝟙 _ := by
  intro h
  rw [target_balance_square] at h
  have hi : (𝟙 _ : _ ⟶ ((transported.obj unitModule).leftDerived 0).obj unitModule) =
      (2 : ℤ) • 𝟙 _ := by
    apply (cancel_epi (restrictedBalance.hom ≫ secondPost.hom)).1
    simpa only [Category.comp_id, Category.assoc] using h
  have hv := ConcreteCategory.congr_hom hi secondClass
  change secondClass = (2 : ℤ) • secondClass at hv
  have hvalue : (1 : R) = 2 := by
    calc
      (1 : R) = secondReadout.hom secondClass := secondClass_read.symm
      _ = secondReadout.hom ((2 : ℤ) • secondClass) := congrArg secondReadout.hom hv
      _ = (2 : ℤ) • secondReadout.hom secondClass := secondReadout.hom.map_smul _ _
      _ = 2 := by
        simpa only [secondClass_read] using
          (show (2 : ℤ) • (1 : R) = 2 by norm_num [zsmul_eq_mul])
  exact (by decide : (1 : R) ≠ 2) hvalue

end MathlibExtTest.BifunctorBalanceExactTargetZModFour
