/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialCofreeConnectingRepresentative

/-!
# The signed native Milnor comparison for the cofree model

An original tuple is lifted through the actual stage units and finite backward cofree sections.
The native connecting characteristic sends its product homology class to the cycle of the
negative original tuple in the chosen limit. The original stage and Roos homology readers
identify these two classes, so the native Milnor inverse followed by the direct Roos reader is
minus the identity on original sequential lim-one. No connecting equation is an input.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite

universe u v

namespace CategoryTheory.Limits.SequentialCofree

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCountableProducts C]

attribute [local instance] HomologicalComplex.complexCountableProductsForRoos

/-- The original product tuple is lifted to the actual integer stage cycles using the original
unit kernel comparison and the native extension cycle comparison. -/
def originalStageCycle (X : ℕᵒᵖ ⥤ C) {A : C} (a : A ⟶ sequentialProduct X) (n : ℕ) :
    A ⟶ ((integerTower C X).obj (op n)).cycles 0 :=
  a ≫ Pi.π _ n ≫ (stageHomologyZeroIso C X n).inv ≫ (stage C X n).isoHomologyπ₀.inv ≫
    ((stage C X n).extendCyclesIso ComplexShape.embeddingUpNat (j := 0) (j' := 0) rfl).inv

/-- The actual stage cycle retains the original unit coordinate before homology. -/
@[reassoc]
theorem originalStageCycle_i (X : ℕᵒᵖ ⥤ C) {A : C}
    (a : A ⟶ sequentialProduct X) (n : ℕ) :
    originalStageCycle C X a n ≫ ((integerTower C X).obj (op n)).iCycles 0 =
      originalStageValue C X a n := by
  simp only [originalStageCycle, originalStageValue, stageObjectIso, Category.assoc,
    HomologicalComplex.extendCyclesIso_inv_iCycles, stageHomologyZeroIso_inv_unit_assoc]

/-- The original stage cycle class reads the same original tuple coordinate. -/
@[reassoc]
theorem originalStageCycle_homology (X : ℕᵒᵖ ⥤ C) {A : C}
    (a : A ⟶ sequentialProduct X) (n : ℕ) :
    originalStageCycle C X a n ≫ ((integerTower C X).obj (op n)).homologyπ 0 ≫
        (integerStageHomologyZeroNatIso C X).hom.app (op n) = a ≫ Pi.π _ n := by
  simp only [originalStageCycle, integerStageHomologyZeroNatIso, Iso.trans_hom,
    Category.assoc, HomologicalComplex.homologyπ_extendHomologyIso_hom_assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    HomologicalComplex.isoHomologyπ_inv_hom_id_assoc, Category.comp_id]

/-- Every original product-cycle projection is the original unit stage cycle. -/
@[reassoc]
theorem originalProductCycles_projection (X : ℕᵒᵖ ⥤ C) {A : C}
    (a : A ⟶ sequentialProduct X) (n : ℕ) :
    (sequentialProduct (integerTower C X)).liftCycles (originalProductCycle C X a) 1
        ((ComplexShape.up ℤ).next_eq' (ComplexShape.up_mk 0 1 rfl))
        (originalProductCycle_cycle C X a) ≫
      HomologicalComplex.cyclesMap
        (Pi.π (fun k : ℕ => (integerTower C X).obj (op k)) n) 0 =
      originalStageCycle C X a n := by
  apply (cancel_mono (((integerTower C X).obj (op n)).iCycles 0)).1
  simp only [Category.assoc, HomologicalComplex.cyclesMap_i,
    HomologicalComplex.liftCycles_i_assoc, originalProductCycle_π, originalStageCycle_i]

/-- The actual original product cycle class in degree zero. -/
def originalProductClass (X : ℕᵒᵖ ⥤ C) {A : C} (a : A ⟶ sequentialProduct X) :
    A ⟶ (sequentialProduct (integerTower C X)).homology 0 :=
  (sequentialProduct (integerTower C X)).liftCycles (originalProductCycle C X a) 1
      ((ComplexShape.up ℤ).next_eq' (ComplexShape.up_mk 0 1 rfl))
      (originalProductCycle_cycle C X a) ≫
    (sequentialProduct (integerTower C X)).homologyπ 0

/-- The actual negative original tuple cycle class in the chosen integer tower limit. -/
def negativeLimitClass (X : ℕᵒᵖ ⥤ C) {A : C} (a : A ⟶ sequentialProduct X) :
    A ⟶ (limit (integerTower C X)).homology 1 :=
  (limit (integerTower C X)).liftCycles (negativeLimitRepresentative C X a) 2
      ((ComplexShape.up ℤ).next_eq' (ComplexShape.up_mk 1 2 rfl))
      (negativeLimitRepresentative_cycle C X a) ≫
    (limit (integerTower C X)).homologyπ 1

/-- The actual chosen-limit representative becomes the negative original product value under
the native complex isomorphism to the original integer Roos complex. -/
theorem negativeLimitRepresentative_roos_one (X : ℕᵒᵖ ⥤ C) {A : C}
    (a : A ⟶ sequentialProduct X) :
    negativeLimitRepresentative C X a ≫ (integerLimitIsoRoos C X).hom.f 1 =
      (-a) ≫ ((roosComplex C X).extendXIso ComplexShape.embeddingUpNat
        (j := 1) (j' := 1) rfl).inv := by
  let e := limit.isoLimitCone ⟨integerLimitCone C X, integerLimitConeIsLimit C X⟩
  have he : e.inv ≫ (integerLimitIsoRoos C X).hom =
      HomologicalComplex.extendMap (limitComplexIsoRoos C X).hom
        ComplexShape.embeddingUpNat := by
    change e.inv ≫ (e.hom ≫ _) = _
    exact e.inv_hom_id_assoc _
  have hf := HomologicalComplex.congr_hom he 1
  simp only [HomologicalComplex.comp_f] at hf
  simp only [negativeLimitRepresentative, Category.assoc]
  rw [hf, HomologicalComplex.extendMap_f _ _ (i := 1) (i' := 1) rfl]
  change (-a) ≫ (sequentialCofreeSecondLimitProductIso C X).inv ≫
      ((limitComplex C X).extendXIso ComplexShape.embeddingUpNat (j := 1) (j' := 1) rfl).inv ≫
        (((limitComplex C X).extendXIso ComplexShape.embeddingUpNat
          (j := 1) (j' := 1) rfl).hom ≫ (sequentialCofreeSecondLimitProductIso C X).hom ≫
            ((roosComplex C X).extendXIso ComplexShape.embeddingUpNat
              (j := 1) (j' := 1) rfl).inv) = _
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- The positive differential leaving integer Roos degree one is genuinely zero. -/
theorem integerRoos_d_one_two (X : ℕᵒᵖ ⥤ C) :
    ((roosComplex C X).extend ComplexShape.embeddingUpNat).d 1 2 = 0 := by
  simpa only [roosComplex_d_succ, comp_zero, zero_comp] using
    HomologicalComplex.extend_d_eq (roosComplex C X) ComplexShape.embeddingUpNat
      (i := 1) (j := 2) (i' := 1) (j' := 2) rfl rfl

/-- Every original tuple is an actual cycle in degree one of the original integer Roos complex.
-/
def originalIntegerRoosCycle (X : ℕᵒᵖ ⥤ C) {A : C} (a : A ⟶ sequentialProduct X) :
    A ⟶ ((roosComplex C X).extend ComplexShape.embeddingUpNat).cycles 1 :=
  ((roosComplex C X).extend ComplexShape.embeddingUpNat).liftCycles
    (a ≫ ((roosComplex C X).extendXIso ComplexShape.embeddingUpNat
      (j := 1) (j' := 1) rfl).inv) 2
    ((ComplexShape.up ℤ).next_eq' (ComplexShape.up_mk 1 2 rfl))
    (by rw [integerRoos_d_one_two, comp_zero])

/-- Native extension carries the original integer Roos cycle to the same original natural-degree
cycle before any quotient is taken. -/
@[reassoc]
theorem originalIntegerRoosCycle_to_nat (X : ℕᵒᵖ ⥤ C) {A : C}
    (a : A ⟶ sequentialProduct X) :
    originalIntegerRoosCycle C X a ≫
        ((roosComplex C X).extendCyclesIso ComplexShape.embeddingUpNat
          (j := 1) (j' := 1) rfl).hom =
      a ≫ ((roosComplex C X).iCyclesIso 1 2
        ((ComplexShape.up ℕ).next_eq' (ComplexShape.up_mk 1 2 rfl))
        (roosComplex_d_succ C X 0)).inv := by
  apply (cancel_mono ((roosComplex C X).iCycles 1)).1
  simp only [Category.assoc, HomologicalComplex.extendCyclesIso_hom_iCycles,
    originalIntegerRoosCycle, HomologicalComplex.liftCycles_i_assoc,
    Iso.inv_hom_id, Category.comp_id, HomologicalComplex.iCyclesIso_inv_hom_id_assoc,
    HomologicalComplex.iCyclesIso_inv_hom_id]

/-- The original integer Roos cycle class reads the original sequential lim-one quotient. -/
@[reassoc]
theorem originalIntegerRoosCycle_homology (X : ℕᵒᵖ ⥤ C) {A : C}
    (a : A ⟶ sequentialProduct X) :
    originalIntegerRoosCycle C X a ≫
        ((roosComplex C X).extend ComplexShape.embeddingUpNat).homologyπ 1 ≫
          ((roosComplex C X).extendHomologyIso ComplexShape.embeddingUpNat
            (j := 1) (j' := 1) rfl).hom ≫ (roosHomologyOneIso C X).hom =
      a ≫ sequentialLimOneπ X := by
  simp only [Category.assoc, HomologicalComplex.homologyπ_extendHomologyIso_hom_assoc,
    originalIntegerRoosCycle_to_nat_assoc, roosHomologyOneIso_original_π]

/-- The actual chosen-limit negative cycle maps to the negative original integer Roos cycle. -/
@[reassoc]
theorem negativeLimitCycles_map (X : ℕᵒᵖ ⥤ C) {A : C} (a : A ⟶ sequentialProduct X) :
    (limit (integerTower C X)).liftCycles (negativeLimitRepresentative C X a) 2
        ((ComplexShape.up ℤ).next_eq' (ComplexShape.up_mk 1 2 rfl))
        (negativeLimitRepresentative_cycle C X a) ≫
      HomologicalComplex.cyclesMap (integerLimitIsoRoos C X).hom 1 =
      originalIntegerRoosCycle C X (-a) := by
  apply (cancel_mono
    (((roosComplex C X).extend ComplexShape.embeddingUpNat).iCycles 1)).1
  simp only [Category.assoc, HomologicalComplex.cyclesMap_i,
    HomologicalComplex.liftCycles_i_assoc, negativeLimitRepresentative_roos_one,
    originalIntegerRoosCycle, HomologicalComplex.liftCycles_i]

/-- The direct original Roos homology reader sends the actual limit representative to minus the
original tuple's native lim-one quotient. -/
@[reassoc]
theorem negativeLimitClass_direct (X : ℕᵒᵖ ⥤ C) {A : C} (a : A ⟶ sequentialProduct X) :
    negativeLimitClass C X a ≫ (integerLimitHomologyOneIso C X).hom =
      (-a) ≫ sequentialLimOneπ X := by
  change (limit (integerTower C X)).liftCycles (negativeLimitRepresentative C X a) 2
      ((ComplexShape.up ℤ).next_eq' (ComplexShape.up_mk 1 2 rfl))
      (negativeLimitRepresentative_cycle C X a) ≫ (limit (integerTower C X)).homologyπ 1 ≫
    (HomologicalComplex.homologyMap (integerLimitIsoRoos C X).hom 1 ≫
      (((roosComplex C X).extendHomologyIso ComplexShape.embeddingUpNat
        (j := 1) (j' := 1) rfl).hom ≫ (roosHomologyOneIso C X).hom)) = _
  simp only [Category.assoc, HomologicalComplex.homologyπ_naturality_assoc,
    negativeLimitCycles_map_assoc, originalIntegerRoosCycle_homology]

section ExactProducts

variable [HasExactLimitsOfShape (Discrete ℕ) C]

/-- The native original product homology chart followed by the original stage-unit homology chart.
-/
def originalProductHomologyIso (X : ℕᵒᵖ ⥤ C) :
    (sequentialProduct (integerTower C X)).homology 0 ≅ sequentialProduct X :=
  HomologicalComplex.sequentialProductHomologyIso (integerTower C X) 0 ≪≫
    Pi.mapIso (fun n : ℕ => (integerStageHomologyZeroNatIso C X).app (op n))

/-- The original product unit class has the original tuple as its native homology readout. -/
theorem originalProductClass_read (X : ℕᵒᵖ ⥤ C) {A : C} (a : A ⟶ sequentialProduct X) :
    originalProductClass C X a ≫ (originalProductHomologyIso C X).hom = a := by
  apply Pi.hom_ext
  intro n
  simp only [originalProductClass, originalProductHomologyIso, Iso.trans_hom, Category.assoc,
    Pi.mapIso_hom_π, HomologicalComplex.sequentialProductHomologyIso_hom_π_assoc,
    HomologicalComplex.homologyπ_naturality_assoc, originalProductCycles_projection_assoc,
    originalStageCycle_homology]

/-- The original product class is the inverse native homology chart of its original tuple. -/
theorem originalProductClass_eq_inv (X : ℕᵒᵖ ⥤ C) {A : C} (a : A ⟶ sequentialProduct X) :
    originalProductClass C X a = a ≫ (originalProductHomologyIso C X).inv :=
  (originalProductHomologyIso C X).eq_comp_inv.mpr (originalProductClass_read C X a)

/-- The actual native connecting map, expressed in the two original readers, sends a to -q(a).
-/
theorem originalNativeConnecting_signed (X : ℕᵒᵖ ⥤ C) {A : C}
    (a : A ⟶ sequentialProduct X) :
    a ≫ (originalProductHomologyIso C X).inv ≫
        (integerRoosShortExact C X).δ 0 1 (ComplexShape.up_mk 0 1 rfl) ≫
          (integerLimitHomologyOneIso C X).hom = (-a) ≫ sequentialLimOneπ X := by
  have h := congrArg (fun f => f ≫ (integerLimitHomologyOneIso C X).hom)
    (nativeConnecting_signed_representative C X a)
  change (originalProductClass C X a ≫
      (integerRoosShortExact C X).δ 0 1 (ComplexShape.up_mk 0 1 rfl)) ≫
        (integerLimitHomologyOneIso C X).hom =
      negativeLimitClass C X a ≫ (integerLimitHomologyOneIso C X).hom at h
  simpa only [Category.assoc, originalProductClass_eq_inv, negativeLimitClass_direct] using h

/-- The native normalized product connecting reader is exactly minus the original quotient map.
-/
@[reassoc]
theorem originalNativeConnecting_eq_neg_π (X : ℕᵒᵖ ⥤ C) :
    (originalProductHomologyIso C X).inv ≫
        (integerRoosShortExact C X).δ 0 1 (ComplexShape.up_mk 0 1 rfl) ≫
          (integerLimitHomologyOneIso C X).hom = -sequentialLimOneπ X := by
  simpa only [Category.id_comp, Preadditive.neg_comp] using
    originalNativeConnecting_signed C X (𝟙 (sequentialProduct X))

/-- The product map of the original stage homology isomorphism is the native map on sequence
products, so the original lim-one quotient naturality applies without a substituted decoder. -/
theorem stageProductIso_hom_eq (X : ℕᵒᵖ ⥤ C) :
    (Pi.mapIso (fun n : ℕ => (integerStageHomologyZeroNatIso C X).app (op n))).hom =
      sequentialProductMap (integerStageHomologyZeroNatIso C X).hom := by
  apply Pi.hom_ext
  intro n
  rw [Pi.mapIso_hom_π, sequentialProductMap_π]

/-- The actual inverse Milnor comparison followed by the direct reader sends the original
quotient projection to its negative. -/
theorem integerMilnorInv_direct_π (X : ℕᵒᵖ ⥤ C) :
    sequentialLimOneπ X ≫ (integerMilnorHomologyOneIso C X).inv ≫
        (integerLimitHomologyOneIso C X).hom = -sequentialLimOneπ X := by
  let eP := Pi.mapIso (fun n : ℕ => (integerStageHomologyZeroNatIso C X).app (op n))
  let eL := (sequentialLimOneFunctor : (ℕᵒᵖ ⥤ C) ⥤ C).mapIso
    (integerStageHomologyZeroNatIso C X)
  have hq : eP.inv ≫
      (sequentialLimOneπ (integerTower C X ⋙
        HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0) ≫ eL.hom) =
      sequentialLimOneπ X := by
    apply eP.inv_comp_eq.mpr
    rw [stageProductIso_hom_eq]
    exact sequentialLimOneπ_comp_map (integerStageHomologyZeroNatIso C X).hom
  calc
    _ = eP.inv ≫ sequentialLimOneπ (integerTower C X ⋙
        HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0) ≫ eL.hom ≫
          (integerMilnorHomologyOneIso C X).inv ≫
            (integerLimitHomologyOneIso C X).hom := by
      simpa only [Category.assoc] using
        congrArg (fun f => f ≫ (integerMilnorHomologyOneIso C X).inv ≫
          (integerLimitHomologyOneIso C X).hom) hq.symm
    _ = eP.inv ≫
        (HomologicalComplex.sequentialProductHomologyIso (integerTower C X) 0).inv ≫
          (integerRoosShortExact C X).δ 0 1 (ComplexShape.up_mk 0 1 rfl) ≫
            (integerLimitHomologyOneIso C X).hom := by
      simpa only [Category.assoc] using
        congrArg (fun f => eP.inv ≫ f ≫ (integerLimitHomologyOneIso C X).hom)
          (integerMilnorHomologyOneIso_native_π C X)
    _ = _ := by
      simpa only [originalProductHomologyIso, Iso.trans_inv, Category.assoc] using
        originalNativeConnecting_eq_neg_π C X

/-- For the actual cofree model, the native inverse Milnor comparison followed by the direct
original Roos reader is minus the identity on the original sequential lim-one object. -/
theorem integerMilnorInv_direct_eq_neg_id (X : ℕᵒᵖ ⥤ C) :
    (integerMilnorHomologyOneIso C X).inv ≫ (integerLimitHomologyOneIso C X).hom =
      -𝟙 (sequentialLimOne X) := by
  haveI : Epi (sequentialLimOneπ X) := by
    change Epi (cokernel.π (sequentialDifference X))
    infer_instance
  apply (cancel_epi (sequentialLimOneπ X)).1
  simp only [Category.assoc, integerMilnorInv_direct_π, Preadditive.comp_neg, Category.comp_id]

/-- The native Milnor homology reader is the negative of the direct original Roos reader. -/
theorem integerMilnorHomologyOneIso_hom_signed (X : ℕᵒᵖ ⥤ C) :
    (integerMilnorHomologyOneIso C X).hom = -(integerLimitHomologyOneIso C X).hom := by
  apply (cancel_epi (integerMilnorHomologyOneIso C X).inv).1
  simp only [Iso.inv_hom_id, Preadditive.comp_neg, integerMilnorInv_direct_eq_neg_id, neg_neg]

end ExactProducts

end CategoryTheory.Limits.SequentialCofree
