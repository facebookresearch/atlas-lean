/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialCofreeSignedLift
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialCofreeCochainMilnor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# A native connecting representative from the original cofree product tuple

An original tuple a gives a product cycle through the actual stage units. Its finite backward
lifts are assembled in the original product of integer cochain complexes. Their cochain
differential comes from the original compatible second-term tuple minus a. The original
cofree limit cone supplies that representative in the chosen complex limit. The three actual
lift equations therefore feed the native connecting-map characteristic directly.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite

universe u v

namespace CategoryTheory.Limits.SequentialCofree

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCountableProducts C]

attribute [local instance] HomologicalComplex.complexCountableProductsForRoos

/-- Native evaluation identifies each degree of the actual complex product with the product of
the original stage objects in that degree. -/
def productDegreeIso (X : ℕᵒᵖ ⥤ C) (i : ℤ) :
    (sequentialProduct (integerTower C X)).X i ≅
      ∏ᶜ fun n : ℕ => ((integerTower C X).obj (op n)).X i :=
  PreservesProduct.iso (HomologicalComplex.eval C (ComplexShape.up ℤ) i)
    (fun n : ℕ => (integerTower C X).obj (op n))

/-- The native evaluation comparison retains every original complex product projection. -/
@[reassoc]
theorem productDegreeIso_hom_π (X : ℕᵒᵖ ⥤ C) (i : ℤ) (n : ℕ) :
    (productDegreeIso C X i).hom ≫ Pi.π _ n =
      (Pi.π (fun k : ℕ => (integerTower C X).obj (op k)) n).f i := by
  simpa only [productDegreeIso, PreservesProduct.iso_hom] using
    piComparison_comp_π (HomologicalComplex.eval C (ComplexShape.up ℤ) i)
      (fun k : ℕ => (integerTower C X).obj (op k)) n

/-- The inverse evaluation comparison retains the same product projections. -/
@[reassoc]
theorem productDegreeIso_inv_π (X : ℕᵒᵖ ⥤ C) (i : ℤ) (n : ℕ) :
    (productDegreeIso C X i).inv ≫
        (Pi.π (fun k : ℕ => (integerTower C X).obj (op k)) n).f i = Pi.π _ n :=
  (productDegreeIso C X i).inv_comp_eq.mpr (productDegreeIso_hom_π C X i n).symm

/-- Native extension identifies the original stage object in each nonnegative degree. -/
abbrev stageObjectIso (X : ℕᵒᵖ ⥤ C) (n k : ℕ) :
    ((integerTower C X).obj (op n)).X (k : ℤ) ≅ (stage C X n).X k :=
  (stage C X n).extendXIso ComplexShape.embeddingUpNat rfl

/-- The actual zero-to-one integer differential commutes with the native stage object charts.
-/
@[reassoc]
theorem stageObjectIso_inv_d_zero_one (X : ℕᵒᵖ ⥤ C) (n : ℕ) :
    (stageObjectIso C X n 0).inv ≫ ((integerTower C X).obj (op n)).d 0 1 =
      sequentialCofreeDifferenceStage C X n ≫ (stageObjectIso C X n 1).inv := by
  change ((stage C X n).extendXIso ComplexShape.embeddingUpNat (j := 0) (j' := 0) rfl).inv ≫
      ((stage C X n).extend ComplexShape.embeddingUpNat).d 0 1 = _
  rw [HomologicalComplex.extend_d_eq _ _ (i := 0) (j := 1) rfl rfl]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, stage_d_zero_one]

/-- The integer successor truncation retains the original degree-zero cofree truncation map. -/
theorem integerTruncation_zero (X : ℕᵒᵖ ⥤ C) (n : ℕ) :
    ((integerTower C X).map (homOfLE (Nat.le_succ n)).op).f 0 =
      (stageObjectIso C X (n + 1) 0).hom ≫
        ((sequentialCofreeFunctor C).obj X).map (homOfLE (Nat.le_succ n)).op ≫
          (stageObjectIso C X n 0).inv :=
  HomologicalComplex.extendMap_f _ _ rfl

/-- The original input coordinate is mapped through its actual cofree unit before any homology
reader is used. -/
def originalStageValue (X : ℕᵒᵖ ⥤ C) {A : C} (a : A ⟶ sequentialProduct X) (n : ℕ) :
    A ⟶ ((integerTower C X).obj (op n)).X 0 :=
  a ≫ Pi.π _ n ≫ ((sequentialCofreeUnit C).app X).app (op n) ≫
    (stageObjectIso C X n 0).inv

/-- Every original unit coordinate is an actual integer stage cycle. -/
theorem originalStageValue_cycle (X : ℕᵒᵖ ⥤ C) {A : C}
    (a : A ⟶ sequentialProduct X) (n : ℕ) :
    originalStageValue C X a n ≫ ((integerTower C X).obj (op n)).d 0 1 = 0 := by
  simpa only [originalStageValue, Category.assoc, stageObjectIso_inv_d_zero_one,
    comp_zero, zero_comp] using
    congrArg (fun f => a ≫ Pi.π (fun k : ℕ => X.obj (op k)) n ≫ f ≫
      (stageObjectIso C X n 1).inv) (sequentialCofreeUnit_stage_difference C X n)

/-- The original unit coordinates are assembled into the actual product complex in degree zero.
-/
def originalProductCycle (X : ℕᵒᵖ ⥤ C) {A : C} (a : A ⟶ sequentialProduct X) :
    A ⟶ (sequentialProduct (integerTower C X)).X 0 :=
  Pi.lift (originalStageValue C X a) ≫ (productDegreeIso C X 0).inv

/-- The finite backward lifts are assembled into the original degree-zero complex product. -/
def backwardProductLift (X : ℕᵒᵖ ⥤ C) {A : C} (a : A ⟶ sequentialProduct X) :
    A ⟶ (sequentialProduct (integerTower C X)).X 0 :=
  Pi.lift (fun n => signedBackwardLift C X a n ≫ (stageObjectIso C X n 0).inv) ≫
    (productDegreeIso C X 0).inv

/-- The actual product cycle has exactly the original unit coordinates. -/
@[reassoc]
theorem originalProductCycle_π (X : ℕᵒᵖ ⥤ C) {A : C}
    (a : A ⟶ sequentialProduct X) (n : ℕ) :
    originalProductCycle C X a ≫
        (Pi.π (fun k : ℕ => (integerTower C X).obj (op k)) n).f 0 =
      originalStageValue C X a n := by
  simp only [originalProductCycle, Category.assoc, productDegreeIso_inv_π, Pi.lift_comp_π]

/-- The actual product lift has exactly the finite backward coordinates. -/
@[reassoc]
theorem backwardProductLift_π (X : ℕᵒᵖ ⥤ C) {A : C}
    (a : A ⟶ sequentialProduct X) (n : ℕ) :
    backwardProductLift C X a ≫
        (Pi.π (fun k : ℕ => (integerTower C X).obj (op k)) n).f 0 =
      signedBackwardLift C X a n ≫ (stageObjectIso C X n 0).inv := by
  simp only [backwardProductLift, Category.assoc, productDegreeIso_inv_π, Pi.lift_comp_π]

/-- The actual complex Roos difference carries the finite backward lift to the original unit cycle.
-/
theorem backwardProductLift_roosDifference (X : ℕᵒᵖ ⥤ C) {A : C}
    (a : A ⟶ sequentialProduct X) :
    backwardProductLift C X a ≫ (sequentialDifference (integerTower C X)).f 0 =
      originalProductCycle C X a := by
  apply (cancel_mono (productDegreeIso C X 0).hom).1
  apply Pi.hom_ext
  intro n
  have h := HomologicalComplex.congr_hom (sequentialDifference_π (integerTower C X) n) 0
  change (sequentialDifference (integerTower C X)).f 0 ≫
      (Pi.π (fun k : ℕ => (integerTower C X).obj (op k)) n).f 0 =
    (Pi.π (fun k : ℕ => (integerTower C X).obj (op k)) n).f 0 -
      (Pi.π (fun k : ℕ => (integerTower C X).obj (op k)) (n + 1)).f 0 ≫
        ((integerTower C X).map (homOfLE (Nat.le_succ n)).op).f 0 at h
  simp only [Category.assoc, productDegreeIso_hom_π, h, Preadditive.comp_sub,
    backwardProductLift_π, backwardProductLift_π_assoc, originalProductCycle_π,
    integerTruncation_zero, Iso.inv_hom_id_assoc, originalStageValue]
  simpa only [Preadditive.sub_comp, Category.assoc] using
    congrArg (fun f => f ≫ (stageObjectIso C X n 0).inv)
      (signedBackwardLift_step_unit C X a n)

/-- Every product unit tuple is a genuine cycle of the original cochain product. -/
theorem originalProductCycle_cycle (X : ℕᵒᵖ ⥤ C) {A : C} (a : A ⟶ sequentialProduct X) :
    originalProductCycle C X a ≫ (sequentialProduct (integerTower C X)).d 0 1 = 0 := by
  apply (cancel_mono (productDegreeIso C X 1).hom).1
  apply Pi.hom_ext
  intro n
  have h := (Pi.π (fun k : ℕ => (integerTower C X).obj (op k)) n).comm 0 1
  simp only [Category.assoc, productDegreeIso_hom_π, ← h,
    originalProductCycle_π_assoc, originalStageValue_cycle, zero_comp]

/-- The negative original tuple is a representative in the actual chosen integer complex limit.
It uses the original cone and object charts before any homology comparison. -/
def negativeLimitRepresentative (X : ℕᵒᵖ ⥤ C) {A : C} (a : A ⟶ sequentialProduct X) :
    A ⟶ (limit (integerTower C X)).X 1 :=
  (-a) ≫ (sequentialCofreeSecondLimitProductIso C X).inv ≫
    ((limitComplex C X).extendXIso ComplexShape.embeddingUpNat (j := 1) (j' := 1) rfl).inv ≫
      (limit.isoLimitCone ⟨integerLimitCone C X, integerLimitConeIsLimit C X⟩).inv.f 1

/-- Every chosen-limit projection of the negative representative is the original signed
second-term coordinate. -/
@[reassoc]
theorem negativeLimitRepresentative_π (X : ℕᵒᵖ ⥤ C) {A : C}
    (a : A ⟶ sequentialProduct X) (n : ℕ) :
    negativeLimitRepresentative C X a ≫ (limit.π (integerTower C X) (op n)).f 1 =
      signedSecondCoordinate C X a n ≫ (stageObjectIso C X n 1).inv := by
  have h := HomologicalComplex.congr_hom
    (limit.isoLimitCone_inv_π ⟨integerLimitCone C X, integerLimitConeIsLimit C X⟩ (op n)) 1
  simp only [HomologicalComplex.comp_f] at h
  simp only [negativeLimitRepresentative, Category.assoc]
  rw [h]
  change (-a) ≫ (sequentialCofreeSecondLimitProductIso C X).inv ≫
      ((limitComplex C X).extendXIso ComplexShape.embeddingUpNat (j := 1) (j' := 1) rfl).inv ≫
        (HomologicalComplex.extendMap ((limitCone C X).π.app (op n))
          ComplexShape.embeddingUpNat).f 1 = _
  rw [HomologicalComplex.extendMap_f _ _ (i := 1) (i' := 1) rfl]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, signedSecondCoordinate]

/-- The product differential of the actual backward lift has the same negative original
coordinates as the chosen-limit representative. -/
theorem backwardProductLift_d_π (X : ℕᵒᵖ ⥤ C) {A : C}
    (a : A ⟶ sequentialProduct X) (n : ℕ) :
    backwardProductLift C X a ≫ (sequentialProduct (integerTower C X)).d 0 1 ≫
        (Pi.π (fun k : ℕ => (integerTower C X).obj (op k)) n).f 1 =
      signedSecondCoordinate C X a n ≫ (stageObjectIso C X n 1).inv := by
  have h := (Pi.π (fun k : ℕ => (integerTower C X).obj (op k)) n).comm 0 1
  rw [← h, backwardProductLift_π_assoc, stageObjectIso_inv_d_zero_one,
    signedBackwardLift_difference_assoc]

/-- The native cochain differential of the actual product lift factors through the original
limit inclusion with the negative original tuple. -/
@[reassoc]
theorem negativeLimitRepresentative_inclusion (X : ℕᵒᵖ ⥤ C) {A : C}
    (a : A ⟶ sequentialProduct X) :
    negativeLimitRepresentative C X a ≫ (sequentialLimitToProduct (integerTower C X)).f 1 =
      backwardProductLift C X a ≫ (sequentialProduct (integerTower C X)).d 0 1 := by
  apply (cancel_mono (productDegreeIso C X 1).hom).1
  apply Pi.hom_ext
  intro n
  have h := HomologicalComplex.congr_hom
    (sequentialLimitToProduct_π (integerTower C X) n) 1
  simp only [HomologicalComplex.comp_f] at h
  simp only [Category.assoc, productDegreeIso_hom_π, h, negativeLimitRepresentative_π,
    backwardProductLift_d_π]

/-- The negative original tuple in the chosen limit is a genuine cycle in degree one. -/
theorem negativeLimitRepresentative_cycle (X : ℕᵒᵖ ⥤ C) {A : C}
    (a : A ⟶ sequentialProduct X) :
    negativeLimitRepresentative C X a ≫ (limit (integerTower C X)).d 1 2 = 0 := by
  haveI : Mono (sequentialLimitToProduct (integerTower C X)) :=
    (integerRoosShortExact C X).mono_f
  apply (cancel_mono ((sequentialLimitToProduct (integerTower C X)).f 2)).1
  simp only [zero_comp, Category.assoc,
    ← (sequentialLimitToProduct (integerTower C X)).comm 1 2,
    negativeLimitRepresentative_inclusion_assoc, Category.assoc,
    (sequentialProduct (integerTower C X)).d_comp_d, comp_zero]

/-- The actual original product cycle, actual finite lift, and negative limit cycle satisfy the
native connecting-map characteristic. No class or connecting-map formula is an input. -/
theorem nativeConnecting_signed_representative (X : ℕᵒᵖ ⥤ C) {A : C}
    (a : A ⟶ sequentialProduct X) :
    (sequentialProduct (integerTower C X)).liftCycles (originalProductCycle C X a) 1
        ((ComplexShape.up ℤ).next_eq' (ComplexShape.up_mk 0 1 rfl))
        (originalProductCycle_cycle C X a) ≫
      (sequentialProduct (integerTower C X)).homologyπ 0 ≫
        (integerRoosShortExact C X).δ 0 1 (ComplexShape.up_mk 0 1 rfl) =
      (limit (integerTower C X)).liftCycles (negativeLimitRepresentative C X a) 2
        ((ComplexShape.up ℤ).next_eq' (ComplexShape.up_mk 1 2 rfl))
        (negativeLimitRepresentative_cycle C X a) ≫
          (limit (integerTower C X)).homologyπ 1 :=
  (integerRoosShortExact C X).δ_eq 0 1 (ComplexShape.up_mk 0 1 rfl)
    (originalProductCycle C X a) (originalProductCycle_cycle C X a)
    (backwardProductLift C X a) (backwardProductLift_roosDifference C X a)
    (negativeLimitRepresentative C X a) (negativeLimitRepresentative_inclusion C X a)
    2 ((ComplexShape.up ℤ).next_eq' (ComplexShape.up_mk 1 2 rfl))

end CategoryTheory.Limits.SequentialCofree
