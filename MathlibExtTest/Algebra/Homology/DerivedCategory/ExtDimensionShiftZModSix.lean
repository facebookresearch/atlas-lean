/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.RegularElementExtComposition
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Module.RingHom
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum

/-!
# Standard dimension shifting with a nonflat integral coefficient

The coefficient Z/6Z has nonzero six-torsion and is not flat. The short
exact integral presentation by multiplication by six has two projective
regular terms. Its degree-zero standard connecting class is nonzero;
its positive-degree connecting maps give dimension shifts and compute
zero higher Ext from that actual two-term presentation. Multiplication
by two is a nonidentity coefficient map in both computing squares.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace MathlibExtTest.ExtDimensionShiftZModSix

private abbrev C := ModuleCat.{0} ℤ
private abbrev A : C := ModuleCat.of ℤ ℤ
private abbrev N : C := ModuleCat.of ℤ (ZMod 6)
private def six : A ⟶ A := ModuleCat.ofHom ((6 : ℤ) • LinearMap.id)
private abbrev S : ShortComplex C := ShortComplex.cokernelSequence six

private instance six_mono : Mono six := by
  apply (ModuleCat.mono_iff_injective six).2
  intro x y h
  change (6 : ℤ) * x = 6 * y at h
  exact mul_left_cancel₀ (by norm_num : (6 : ℤ) ≠ 0) h

private def hS : S.ShortExact := ShortComplex.shortExact_cokernelSequence six
private instance projective_first : Projective S.X₁ := inferInstanceAs (Projective A)
private instance projective_middle : Projective S.X₂ := inferInstanceAs (Projective A)

private theorem six_smul_zero (x : N) : (6 : ℤ) • x = 0 := by
  change (6 : ZMod 6) * x = 0
  norm_num

private theorem N_not_flat : ¬ Module.Flat ℤ N := by
  intro h
  letI : Module.Flat ℤ N := h
  have h6 : (6 : ℤ) ≠ 0 := by norm_num
  have hr : IsRegular (6 : ℤ) :=
    ⟨fun _ _ h => mul_left_cancel₀ h6 h, fun _ _ h => mul_right_cancel₀ h6 h⟩
  have hi := Module.Flat.isSMulRegular_of_isRegular (M := N) hr
  have hx : (6 : ℤ) • (1 : N) = (6 : ℤ) • (0 : N) := by
    rw [six_smul_zero, smul_zero]
  have h10 := hi hx
  norm_num at h10

private def coefficientTwo : N ⟶ N := ModuleCat.ofHom ((2 : ℤ) • LinearMap.id)
private def coefficientThree : N ⟶ N := ModuleCat.ofHom ((3 : ℤ) • LinearMap.id)
private theorem coefficientTwo_value : coefficientTwo.hom (1 : N) = (2 : ZMod 6) := by
  change (2 : ℤ) • (1 : ZMod 6) = 2
  norm_num

private def mapOne : A ⟶ N := ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ N 1)
private def e0 : Ext.{0} A N 0 := Ext.mk₀ mapOne
private def e1 : Ext.{0} S.X₃ N 1 := Ext.δ hS 0 1 rfl e0

private theorem e1_ne_zero : e1 ≠ 0 := by
  intro h
  have hz : hS.extClass.comp (Ext.mk₀ mapOne) (add_zero 1) = 0 := by
    simpa [e1, e0, Ext.δ_apply, Units.smul_def] using h
  obtain ⟨l, hl⟩ := (hS.extClass_comp_mk₀_eq_zero_iff mapOne).1 hz
  have hv := ConcreteCategory.congr_hom hl (1 : A)
  change l.hom ((6 : ℤ) • (1 : A)) = (1 : N) at hv
  rw [l.hom.map_smul, six_smul_zero] at hv
  norm_num at hv

private theorem coefficientTwo_e1_ne_zero :
    e1.comp (Ext.mk₀ coefficientTwo) (add_zero 1) ≠ 0 := by
  intro h
  have hn := Ext.δ_naturality hS hS (𝟙 S) coefficientTwo 0 e0
  have hn' : Ext.δ hS 0 1 rfl (e0.comp (Ext.mk₀ coefficientTwo) (add_zero 0)) =
      e1.comp (Ext.mk₀ coefficientTwo) (add_zero 1) := by
    simpa only [ShortComplex.id_τ₁, ShortComplex.id_τ₃, Ext.mk₀_id_comp] using hn
  have hz : hS.extClass.comp (Ext.mk₀ (mapOne ≫ coefficientTwo)) (add_zero 1) = 0 := by
    have h0 := hn'.trans h
    simpa [e0, Ext.δ_apply, Units.smul_def, Ext.mk₀_comp_mk₀] using h0
  obtain ⟨l, hl⟩ := (hS.extClass_comp_mk₀_eq_zero_iff (mapOne ≫ coefficientTwo)).1 hz
  have hv := ConcreteCategory.congr_hom hl (1 : A)
  change l.hom ((6 : ℤ) • (1 : A)) = (2 : N) at hv
  rw [l.hom.map_smul, six_smul_zero] at hv
  norm_num at hv

private theorem coefficientTwo_comp_three : coefficientTwo ≫ coefficientThree = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (3 : ℤ) • ((2 : ℤ) • x) = 0
  rw [smul_smul]
  simpa only [show (3 : ℤ) * 2 = 6 by norm_num] using six_smul_zero x

private theorem coefficient_composition_kills_e1 :
    (e1.comp (Ext.mk₀ coefficientTwo) (add_zero 1)).comp
        (Ext.mk₀ coefficientThree) (add_zero 1) = 0 := by
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
    coefficientTwo_comp_three, Ext.mk₀_zero, Ext.comp_zero]

private def shift : AddCommGrpCat.of (Ext.{0} S.X₁ N 1) ≅
    AddCommGrpCat.of (Ext.{0} S.X₃ N 2) :=
  Ext.standardDimensionShiftIso hS N 1 (by decide)

private theorem higher_ext_zero (e : Ext.{0} S.X₃ N 2) : e = 0 := by
  have h := Ext.eq_zero_of_projective (shift.inv.hom e)
  have hi := ConcreteCategory.congr_hom shift.inv_hom_id e
  have hv := congrArg shift.hom.hom h
  exact hi.symm.trans (hv.trans (map_zero _))

private def splitStep : ShortComplex C := ShortComplex.mk (0 : (0 : C) ⟶ A) (𝟙 A) (by simp)
private def splitStepSplitting : splitStep.Splitting where
  r := 0
  s := 𝟙 A
  f_r := by simp
  s_g := by simp
  id := by simp
private def hSplit : splitStep.ShortExact := splitStepSplitting.shortExact
private instance split_middle_projective : Projective splitStep.X₂ := inferInstanceAs (Projective A)
private abbrev kernelIdentification : splitStep.X₃ ≅ S.X₁ := Iso.refl A

private def twoShift : AddCommGrpCat.of (Ext.{0} splitStep.X₁ N 1) ≅
    AddCommGrpCat.of (Ext.{0} S.X₃ N 3) :=
  Ext.standardTwoStepDimensionShiftIso hS hSplit kernelIdentification N 1 (by decide)

private theorem third_ext_zero (e : Ext.{0} S.X₃ N 3) : e = 0 := by
  have h := Ext.eq_zero_of_projective (twoShift.inv.hom e)
  have hi := ConcreteCategory.congr_hom twoShift.inv_hom_id e
  have hv := congrArg twoShift.hom.hom h
  exact hi.symm.trans (hv.trans (map_zero _))

example : ¬ Module.Flat ℤ N := N_not_flat
example : coefficientTwo.hom (1 : N) = (2 : ZMod 6) := coefficientTwo_value
example : coefficientTwo ≠ 𝟙 N := by
  intro h
  have hv := ConcreteCategory.congr_hom h (1 : N)
  rw [coefficientTwo_value] at hv
  norm_num at hv
example : e1 ≠ 0 := e1_ne_zero
example : e1.comp (Ext.mk₀ coefficientTwo) (add_zero 1) ≠ 0 := coefficientTwo_e1_ne_zero
example : coefficientTwo ≫ coefficientThree = 0 := coefficientTwo_comp_three
example : (e1.comp (Ext.mk₀ coefficientTwo) (add_zero 1)).comp
    (Ext.mk₀ coefficientThree) (add_zero 1) = 0 := coefficient_composition_kills_e1
example : Ext.δ hS 0 1 rfl (e0.comp (Ext.mk₀ coefficientTwo) (add_zero 0)) =
    e1.comp (Ext.mk₀ coefficientTwo) (add_zero 1) := by
  have h := Ext.δ_naturality hS hS (𝟙 S) coefficientTwo 0 e0
  simpa only [ShortComplex.id_τ₁, ShortComplex.id_τ₃, Ext.mk₀_id_comp] using h
example (e : Ext.{0} S.X₁ N 1) : shift.hom.hom e = Ext.δ hS 1 2 rfl e := rfl
example : (extFunctorObj S.X₁ 1).map coefficientTwo ≫ shift.hom =
    shift.hom ≫ (extFunctorObj S.X₃ 2).map coefficientTwo := by
  have h := Ext.standardDimensionShiftIso_naturality hS hS (𝟙 S) coefficientTwo 1 (by decide)
  simpa only [ShortComplex.id_τ₁, ShortComplex.id_τ₃, op_id, Functor.map_id,
    NatTrans.id_app, Category.id_comp] using h
example : (extFunctorObj S.X₃ 2).map coefficientTwo ≫ shift.inv =
    shift.inv ≫ (extFunctorObj S.X₁ 1).map coefficientTwo := by
  have h := Ext.standardDimensionShiftIso_inverse_naturality hS hS (𝟙 S) coefficientTwo 1 (by decide)
  simpa only [ShortComplex.id_τ₁, ShortComplex.id_τ₃, op_id, Functor.map_id,
    NatTrans.id_app, Category.id_comp] using h
example (e : Ext.{0} S.X₃ N 2) : e = 0 := higher_ext_zero e
example (e : Ext.{0} S.X₃ N 3) : e = 0 := third_ext_zero e
example (e : Ext.{0} splitStep.X₁ N 1) :
    twoShift.hom.hom e = Ext.δ hS 2 3 rfl
      ((Ext.mk₀ kernelIdentification.inv).comp (Ext.δ hSplit 1 2 rfl e) (zero_add 2)) := rfl
example (e : Ext.{0} splitStep.X₁ N 1) :
    Ext.δ hS 2 3 rfl
        ((Ext.mk₀ kernelIdentification.inv).comp (Ext.δ hSplit 1 2 rfl e) (zero_add 2)) =
      (Int.negOnePow 3 * Int.negOnePow 2) •
        (((hS.extClass.comp (Ext.mk₀ kernelIdentification.inv) (add_zero 1)).comp hSplit.extClass rfl).comp
          e (by decide)) :=
  Ext.δ_twoStep hS hSplit kernelIdentification N 1 e

section PrincipalComposition

private def integralUnop : ℤᵐᵒᵖ →+* ℤ where
  toFun := MulOpposite.unop
  map_one' := rfl
  map_mul' a b := mul_comm _ _
  map_zero' := rfl
  map_add' _ _ := rfl

private instance rightSixModule : Module ℤᵐᵒᵖ (ZMod 6) :=
  Module.compHom (ZMod 6) integralUnop

private abbrev rightN := ModuleCat.of ℤᵐᵒᵖ (ZMod 6)
private abbrev rightX := ModuleCat.RegularElement.quotient.{0, 0} ℤ 6
private def rightTwo : rightN ⟶ rightN := ModuleCat.ofHom ((2 : ℤ) • LinearMap.id)
private def rightThree : rightN ⟶ rightN := ModuleCat.ofHom ((3 : ℤ) • LinearMap.id)
private theorem regularSix : IsLeftRegular (6 : ℤ) := by
  intro x y h
  exact mul_left_cancel₀ (by norm_num : (6 : ℤ) ≠ 0) h

private abbrev actionSix := AddCommGrpCat.ofHom
  (ModuleCat.RegularElement.coefficientRightAction ℤ 6 rightN)
private theorem actionSix_zero : actionSix = 0 := by
  apply AddCommGrpCat.ext
  intro x
  change (6 : ZMod 6) * x = 0
  norm_num

private def cokernelReader :
    ModuleCat.RegularElement.coefficientRightCokernel ℤ 6 rightN ⟶
      AddCommGrpCat.of (ZMod 6) :=
  cokernel.desc actionSix (𝟙 _) (by rw [actionSix_zero]; simp)
private def principalReader : AddCommGrpCat.of (Ext.{0} rightX rightN 1) ⟶
    AddCommGrpCat.of (ZMod 6) :=
  (ModuleCat.RegularElement.quotientExtOneIso ℤ rightN 6 regularSix).hom ≫ cokernelReader
private theorem principalReader_class (x : rightN) :
    principalReader.hom
      (ModuleCat.RegularElement.quotientExtOneClass ℤ rightN 6 regularSix x) = x := by
  change cokernelReader.hom
    ((ModuleCat.RegularElement.quotientExtOneIso ℤ rightN 6 regularSix).hom.hom _) = _
  rw [ModuleCat.RegularElement.quotientExtOneIso_class]
  exact ConcreteCategory.congr_hom (cokernel.π_desc _ _ _) x

private def sourceTwo : rightX ⟶ rightX :=
  ModuleCat.RegularElement.quotientMap ℤ 6 6 2 2 (by norm_num)
private def sourceThree : rightX ⟶ rightX :=
  ModuleCat.RegularElement.quotientMap ℤ 6 6 3 3 (by norm_num)
private def transportTwo : AddCommGrpCat.of (Ext.{0} rightX rightN 1) ⟶
    AddCommGrpCat.of (Ext.{0} rightX rightN 1) :=
  ((extFunctor 1).map sourceTwo.op).app rightN ≫ (extFunctorObj rightX 1).map rightTwo
private def transportThree : AddCommGrpCat.of (Ext.{0} rightX rightN 1) ⟶
    AddCommGrpCat.of (Ext.{0} rightX rightN 1) :=
  ((extFunctor 1).map sourceThree.op).app rightN ≫ (extFunctorObj rightX 1).map rightThree
private def principalOne : Ext.{0} rightX rightN 1 :=
  ModuleCat.RegularElement.quotientExtOneClass ℤ rightN 6 regularSix 1

private theorem transportTwo_value : principalReader.hom (transportTwo.hom principalOne) = 4 := by
  change principalReader.hom
    (((Ext.mk₀ sourceTwo).comp principalOne (zero_add 1)).comp (Ext.mk₀ rightTwo) (add_zero 1)) = 4
  rw [ModuleCat.RegularElement.quotientExtOneClass_map, principalReader_class]
  change (2 : ZMod 6) * (2 * 1) = 4
  norm_num

example : transportTwo.hom principalOne ≠ 0 := by
  intro h
  have hv := congrArg principalReader.hom h
  rw [transportTwo_value, map_zero] at hv
  norm_num at hv

example : transportTwo ≫ transportThree ≫
      (ModuleCat.RegularElement.quotientExtOneIso ℤ rightN 6 regularSix).hom =
    (ModuleCat.RegularElement.quotientExtOneIso ℤ rightN 6 regularSix).hom ≫
      ModuleCat.RegularElement.coefficientPresentationCokernelMap ℤ 6 6 (2 * 3) (2 * 3)
        (ModuleCat.RegularElement.presentation_composite_relation ℤ 6 6 6 2 2 3 3
          (by norm_num) (by norm_num)) (rightTwo ≫ rightThree) :=
  ModuleCat.RegularElement.quotientExtOneIso_composition ℤ 6 6 6 2 2 3 3
    regularSix regularSix regularSix (by norm_num) (by norm_num) rightTwo rightThree

example : principalReader.hom (transportTwo.hom principalOne) = (4 : ZMod 6) :=
  transportTwo_value

example : transportThree.hom (transportTwo.hom principalOne) = 0 := by
  change ((Ext.mk₀ sourceThree).comp
    (((Ext.mk₀ sourceTwo).comp principalOne (zero_add 1)).comp (Ext.mk₀ rightTwo) (add_zero 1))
    (zero_add 1)).comp (Ext.mk₀ rightThree) (add_zero 1) = 0
  rw [ModuleCat.RegularElement.quotientExtOneClass_map,
    ModuleCat.RegularElement.quotientExtOneClass_map]
  have hx : rightThree.hom (ModuleCat.RegularElement.coefficientRightAction ℤ 3 rightN
      (rightTwo.hom (ModuleCat.RegularElement.coefficientRightAction ℤ 2 rightN 1))) = 0 := by
    change (3 : ZMod 6) * (3 * (2 * (2 * 1))) = 0
    norm_num
  rw [hx]
  apply (Iso.addCommGroupIsoToAddEquiv
    (ModuleCat.RegularElement.quotientExtOneIso ℤ rightN 6 regularSix)).injective
  change (ModuleCat.RegularElement.quotientExtOneIso ℤ rightN 6 regularSix).hom.hom
    (ModuleCat.RegularElement.quotientExtOneClass ℤ rightN 6 regularSix 0) = _
  rw [ModuleCat.RegularElement.quotientExtOneIso_class, map_zero, map_zero]

end PrincipalComposition

end MathlibExtTest.ExtDimensionShiftZModSix
