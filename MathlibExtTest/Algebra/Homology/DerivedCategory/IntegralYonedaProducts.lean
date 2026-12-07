/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.RegularElementExtFunctor
public import MathlibExt.CategoryTheory.Abelian.Ext.ResolutionYonedaProducts
public import MathlibExt.CategoryTheory.Abelian.Ext.ConnectingYonedaProducts
public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientDimensionShiftProducts
public import MathlibExt.CategoryTheory.Abelian.Ext.BalancedYonedaProducts
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum

/-!
# Integral Yoneda products and the graded connecting sign

The principal integral quotient by six is a nonflat coefficient. Its
projective presentation constructs a first Ext class read as one modulo six.
Postcomposition by two retains a nonzero product read as two. The next
coefficient product by three is zero. Injective-resolution cohomology gives
the same products through its augmentation-based reader.

Two first Ext classes have zero product here, as the projective presentation
computes zero second Ext. A separate Hom-complex cochain computation has
nonzero Leibniz terms read as three and five; the differential of the product
is read as four, using three minus five.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
  CochainComplex CochainComplex.HomComplex

namespace MathlibExtTest.IntegralYonedaProducts

private abbrev C := ModuleCat.{0} ℤᵐᵒᵖ
private abbrev A : C := ModuleCat.RegularElement.rightRegular.{0, 0} ℤ
private abbrev X : C := ModuleCat.RegularElement.quotient.{0, 0} ℤ 6
private abbrev d6 : A ⟶ A := ModuleCat.RegularElement.leftMultiplication.{0, 0} ℤ 6
private abbrev q : A ⟶ X := cokernel.π d6
private def one : A := ULift.up (MulOpposite.op (1 : ℤ))
private def xone : X := q.hom one

private theorem regularSix : IsLeftRegular (6 : ℤ) := by
  intro x y h
  exact mul_left_cancel₀ (by norm_num : (6 : ℤ) ≠ 0) h

private def modSix : A →+ ZMod 6 where
  toFun x := (x.down.unop : ZMod 6)
  map_zero' := rfl
  map_add' x y := Int.cast_add _ _

private theorem relation_in_kernel : d6.hom.range.toAddSubgroup ≤ modSix.ker := by
  rintro y ⟨x, rfl⟩
  change ((6 * x.down.unop : ℤ) : ZMod 6) = 0
  rw [Int.cast_mul]
  norm_num

private def quotientReader : A ⧸ d6.hom.range →+ ZMod 6 :=
  QuotientAddGroup.lift d6.hom.range.toAddSubgroup modSix relation_in_kernel
private def readerX : X →+ ZMod 6 :=
  quotientReader.comp (ModuleCat.cokernelIsoRangeQuotient d6).hom.hom.toAddMonoidHom

private theorem readerX_one : readerX xone = (1 : ZMod 6) := by
  have h := ConcreteCategory.congr_hom
    (ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom (f := d6)) one
  change (ModuleCat.cokernelIsoRangeQuotient d6).hom.hom xone = d6.hom.range.mkQ one at h
  change quotientReader ((ModuleCat.cokernelIsoRangeQuotient d6).hom.hom xone) = 1
  rw [h]
  change modSix one = 1
  simp [modSix, one]

private theorem xone_ne_zero : xone ≠ 0 := by
  intro h
  have hv := congrArg readerX h
  rw [readerX_one, map_zero] at hv
  norm_num at hv

private theorem six_smul_X (x : X) : MulOpposite.op (6 : ℤ) • x = 0 := by
  obtain ⟨a, rfl⟩ := (ModuleCat.epi_iff_surjective q).1 inferInstance x
  have h := ConcreteCategory.congr_hom (cokernel.condition d6) a
  change q.hom (d6.hom a) = 0 at h
  have hd : d6.hom a = MulOpposite.op (6 : ℤ) • a := by
    apply ULift.ext
    apply MulOpposite.unop_injective
    change 6 * a.down.unop = a.down.unop * 6
    exact mul_comm _ _
  rw [hd, q.hom.map_smul] at h
  exact h

private theorem X_not_flat : ¬ Module.Flat ℤᵐᵒᵖ X := by
  intro h
  letI : Module.Flat ℤᵐᵒᵖ X := h
  have h6 : (MulOpposite.op (6 : ℤ) : ℤᵐᵒᵖ) ≠ 0 := by
    intro h0
    have hv := congrArg MulOpposite.unop h0
    norm_num at hv
  have hr : IsRegular (MulOpposite.op (6 : ℤ) : ℤᵐᵒᵖ) :=
    ⟨fun _ _ h => mul_left_cancel₀ h6 h, fun _ _ h => mul_right_cancel₀ h6 h⟩
  have hi := Module.Flat.isSMulRegular_of_isRegular (M := X) hr
  have hx : MulOpposite.op (6 : ℤ) • xone = MulOpposite.op (6 : ℤ) • (0 : X) := by
    rw [six_smul_X, smul_zero]
  exact xone_ne_zero (hi hx)

private abbrev actionX := AddCommGrpCat.ofHom
  (ModuleCat.RegularElement.coefficientRightAction ℤ 6 X)
private theorem readerX_action : actionX ≫ AddCommGrpCat.ofHom readerX = 0 := by
  apply AddCommGrpCat.ext
  intro x
  change readerX (MulOpposite.op (6 : ℤ) • x) = 0
  rw [six_smul_X, map_zero]

private def readerExt : AddCommGrpCat.of (Ext.{0} X X 1) ⟶ AddCommGrpCat.of (ZMod 6) :=
  (ModuleCat.RegularElement.quotientExtOneIso ℤ X 6 regularSix).hom ≫
    cokernel.desc actionX (AddCommGrpCat.ofHom readerX) readerX_action
private def e : Ext.{0} X X 1 :=
  ModuleCat.RegularElement.quotientExtOneClass ℤ X 6 regularSix xone

private theorem readerExt_class (x : X) :
    readerExt.hom (ModuleCat.RegularElement.quotientExtOneClass ℤ X 6 regularSix x) = readerX x := by
  change (cokernel.desc actionX (AddCommGrpCat.ofHom readerX) readerX_action).hom
    ((ModuleCat.RegularElement.quotientExtOneIso ℤ X 6 regularSix).hom.hom _) = _
  rw [ModuleCat.RegularElement.quotientExtOneIso_class]
  exact ConcreteCategory.congr_hom (cokernel.π_desc _ _ _) x
private theorem readerExt_e : readerExt.hom e = (1 : ZMod 6) :=
  (readerExt_class xone).trans readerX_one

private def coefficientTwo : X ⟶ X :=
  ModuleCat.ofHom ((MulOpposite.op (2 : ℤ)) • LinearMap.id)
private def coefficientThree : X ⟶ X :=
  ModuleCat.ofHom ((MulOpposite.op (3 : ℤ)) • LinearMap.id)

private theorem readerX_two (x : X) : readerX (coefficientTwo.hom x) = readerX x + readerX x := by
  change readerX (MulOpposite.op (2 : ℤ) • x) = _
  rw [show (MulOpposite.op (2 : ℤ) : ℤᵐᵒᵖ) = 1 + 1 by rfl,
    add_smul, one_smul, map_add]
private theorem readerX_three (x : X) :
    readerX (coefficientThree.hom x) = readerX x + readerX x + readerX x := by
  change readerX (MulOpposite.op (3 : ℤ) • x) = _
  rw [show (MulOpposite.op (3 : ℤ) : ℤᵐᵒᵖ) = (1 + 1) + 1 by rfl,
    add_smul, add_smul, one_smul, map_add, map_add]

private theorem coefficientTwo_comp_three : coefficientTwo ≫ coefficientThree = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change MulOpposite.op (3 : ℤ) • (MulOpposite.op (2 : ℤ) • x) = 0
  rw [smul_smul]
  have h : (MulOpposite.op (3 : ℤ) : ℤᵐᵒᵖ) * MulOpposite.op 2 = MulOpposite.op 6 := by
    apply MulOpposite.unop_injective
    norm_num
  rw [h, six_smul_X]
private theorem coefficientThree_comp_two : coefficientThree ≫ coefficientTwo = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change MulOpposite.op (2 : ℤ) • (MulOpposite.op (3 : ℤ) • x) = 0
  rw [smul_smul]
  have h : (MulOpposite.op (2 : ℤ) : ℤᵐᵒᵖ) * MulOpposite.op 3 = MulOpposite.op 6 := by
    apply MulOpposite.unop_injective
    norm_num
  rw [h, six_smul_X]

private theorem readerExt_two :
    readerExt.hom (e.comp (Ext.mk₀ coefficientTwo) (add_zero 1)) = (2 : ZMod 6) := by
  rw [ModuleCat.RegularElement.quotientExtOneClass_postcomp, readerExt_class,
    readerX_two, readerX_one]
  norm_num

private abbrev I : InjectiveResolution X := InjectiveResolution.of X
private def modelOne : CohomologyClass I.cochainComplex I.cochainComplex 1 :=
  (Ext.injectiveYonedaEquiv I I 1).symm e
private def modelTwo : CohomologyClass I.cochainComplex I.cochainComplex 0 :=
  (Ext.injectiveYonedaEquiv I I 0).symm (Ext.mk₀ coefficientTwo)
private def modelThree : CohomologyClass I.cochainComplex I.cochainComplex 0 :=
  (Ext.injectiveYonedaEquiv I I 0).symm (Ext.mk₀ coefficientThree)

private theorem modelOne_reader : Ext.injectiveYonedaReader I I 1 modelOne = e := by
  rw [← Ext.injectiveYonedaEquiv_apply]
  exact (Ext.injectiveYonedaEquiv I I 1).apply_symm_apply e
private theorem modelTwo_reader : Ext.injectiveYonedaReader I I 0 modelTwo = Ext.mk₀ coefficientTwo := by
  rw [← Ext.injectiveYonedaEquiv_apply]
  exact (Ext.injectiveYonedaEquiv I I 0).apply_symm_apply (Ext.mk₀ coefficientTwo)
private theorem modelThree_reader : Ext.injectiveYonedaReader I I 0 modelThree = Ext.mk₀ coefficientThree := by
  rw [← Ext.injectiveYonedaEquiv_apply]
  exact (Ext.injectiveYonedaEquiv I I 0).apply_symm_apply (Ext.mk₀ coefficientThree)

private theorem model_product_read_two :
    readerExt.hom (Ext.injectiveYonedaReader I I 1 (modelOne.comp modelTwo (add_zero 1))) =
      (2 : ZMod 6) := by
  rw [Ext.injectiveYonedaReader_comp, modelOne_reader, modelTwo_reader]
  exact readerExt_two

private abbrev P : ProjectiveResolution X := ProjectiveResolution.of X
private def mixedOne : CohomologyClass P.cochainComplex I.cochainComplex 1 :=
  (Ext.balancedYonedaEquiv P I I 1).symm e
private def mixedTwo : CohomologyClass P.cochainComplex I.cochainComplex 0 :=
  (Ext.balancedYonedaEquiv P I I 0).symm (Ext.mk₀ coefficientTwo)
private def mixedProduct : CohomologyClass P.cochainComplex I.cochainComplex 1 :=
  Ext.balancedYonedaProduct P I P I I rfl mixedOne mixedTwo
private theorem mixedProduct_read_two :
    readerExt.hom (Ext.balancedYonedaEquiv P I I 1 mixedProduct) = (2 : ZMod 6) := by
  rw [Ext.balancedYonedaEquiv_product]
  simp only [mixedOne, mixedTwo, AddEquiv.apply_symm_apply]
  exact readerExt_two

private abbrev S := ModuleCat.RegularElement.sequence.{0, 0} ℤ 6
private def hS : S.ShortExact := ModuleCat.RegularElement.sequence_shortExact.{0, 0} ℤ 6 regularSix
private def shift : AddCommGrpCat.of (Ext.{0} A X 1) ≅ AddCommGrpCat.of (Ext.{0} X X 2) :=
  Ext.standardDimensionShiftIso hS X 1 (by decide)
private theorem second_ext_zero (z : Ext.{0} X X 2) : z = 0 := by
  have hz := Ext.eq_zero_of_projective (shift.inv.hom z)
  have hi := ConcreteCategory.congr_hom shift.inv_hom_id z
  exact hi.symm.trans ((congrArg shift.hom.hom hz).trans (map_zero _))

private abbrev coefficientStep : ShortComplex C := ShortComplex.cokernelSequence (Injective.ι X)
private def hCoefficientStep : coefficientStep.ShortExact :=
  ShortComplex.shortExact_cokernelSequence (Injective.ι X)
private def coefficientLift : Ext.{0} X coefficientStep.X₃ 0 :=
  Classical.choose (Ext.coefficientConnecting_surjective hCoefficientStep X 0 e)
private theorem coefficientLift_boundary : coefficientLift.comp hCoefficientStep.extClass rfl = e :=
  Classical.choose_spec (Ext.coefficientConnecting_surjective hCoefficientStep X 0 e)

private def sourceTwo : X ⟶ X :=
  ModuleCat.RegularElement.quotientMap ℤ 6 6 2 2 (by norm_num)
private theorem readerExt_source_two :
    readerExt.hom ((Ext.mk₀ sourceTwo).comp e (zero_add 1)) = (2 : ZMod 6) := by
  rw [ModuleCat.RegularElement.quotientExtOneClass_precomp, readerExt_class]
  change readerX (coefficientTwo.hom xone) = 2
  rw [readerX_two, readerX_one]
  norm_num

example : ¬ Module.Flat ℤᵐᵒᵖ X := X_not_flat
example : readerExt.hom e = (1 : ZMod 6) := readerExt_e
example : readerExt.hom (e.comp (Ext.mk₀ coefficientTwo) (add_zero 1)) = (2 : ZMod 6) := readerExt_two
example : e.comp (Ext.mk₀ coefficientTwo) (add_zero 1) ≠ 0 := by
  intro h
  have hv := congrArg readerExt.hom h
  rw [readerExt_two, map_zero] at hv
  norm_num at hv
example : coefficientTwo ≫ coefficientThree = 0 := coefficientTwo_comp_three
example : (e.comp (Ext.mk₀ coefficientTwo) (add_zero 1)).comp
    (Ext.mk₀ coefficientThree) (add_zero 1) = 0 := by
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
    coefficientTwo_comp_three, Ext.mk₀_zero, Ext.comp_zero]
example : readerExt.hom
    (Ext.injectiveYonedaReader I I 1 (modelOne.comp modelTwo (add_zero 1))) = (2 : ZMod 6) :=
  model_product_read_two
example : modelOne.comp modelTwo (add_zero 1) ≠ 0 := by
  intro h
  have hv := congrArg (fun a => readerExt.hom (Ext.injectiveYonedaReader I I 1 a)) h
  rw [model_product_read_two, map_zero, map_zero] at hv
  norm_num at hv
example : (modelOne.comp modelTwo (add_zero 1)).comp modelThree (add_zero 1) = 0 := by
  apply (Ext.injectiveYonedaEquiv I I 1).injective
  simp only [Ext.injectiveYonedaEquiv_apply, Ext.injectiveYonedaReader_comp,
    modelOne_reader, modelTwo_reader, modelThree_reader]
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
    coefficientTwo_comp_three, Ext.mk₀_zero, Ext.comp_zero, map_zero]
example : modelOne.comp modelOne rfl = 0 := by
  apply (Ext.injectiveYonedaEquiv I I 2).injective
  simp only [Ext.injectiveYonedaEquiv_apply, Ext.injectiveYonedaReader_comp,
    modelOne_reader, map_zero]
  exact second_ext_zero _
example : readerExt.hom (Ext.balancedYonedaEquiv P I I 1 mixedProduct) = (2 : ZMod 6) :=
  mixedProduct_read_two
example : mixedProduct ≠ 0 := by
  intro h
  have hv := congrArg (fun a => readerExt.hom (Ext.balancedYonedaEquiv P I I 1 a)) h
  rw [mixedProduct_read_two, map_zero, map_zero] at hv
  norm_num at hv
example : readerExt.hom (coefficientLift.comp hCoefficientStep.extClass rfl) = (1 : ZMod 6) := by
  rw [coefficientLift_boundary, readerExt_e]
example : readerExt.hom
    (((Ext.yonedaPostcomp hCoefficientStep.extClass rfl).app (Opposite.op X)).hom
      ((Ext.mk₀ sourceTwo).comp coefficientLift (zero_add 0))) = (2 : ZMod 6) := by
  change readerExt.hom (((Ext.mk₀ sourceTwo).comp coefficientLift (zero_add 0)).comp
    hCoefficientStep.extClass rfl) = 2
  rw [Ext.comp_assoc (Ext.mk₀ sourceTwo) coefficientLift hCoefficientStep.extClass
    (zero_add 0) rfl (by omega), coefficientLift_boundary]
  exact readerExt_source_two
example : readerExt.hom (((Ext.standardConnectingNatTrans hS 0).app X).hom
    (Ext.mk₀ (ModuleCat.RegularElement.regularHomFrom ℤ X xone))) = (5 : ZMod 6) := by
  change (cokernel.desc actionX (AddCommGrpCat.ofHom readerX) readerX_action).hom
    ((ModuleCat.RegularElement.quotientExtOneIso ℤ X 6 regularSix).hom.hom
      (Ext.δ hS 0 1 rfl (Ext.mk₀ (ModuleCat.RegularElement.regularHomFrom ℤ X xone)))) = 5
  rw [ModuleCat.RegularElement.connecting_coordinates, map_neg]
  have h := ConcreteCategory.congr_hom
    (cokernel.π_desc actionX (AddCommGrpCat.ofHom readerX) readerX_action) xone
  rw [h, readerX_one]
  norm_num

section Leibniz

private def window : CochainComplex C ℤ where
  X _ := X
  d i j := if i = 0 ∧ j = 1 then coefficientTwo else
    if i = 1 ∧ j = 2 then coefficientThree else 0
  shape i j h := by
    have h0 : ¬ (i = 0 ∧ j = 1) := by rintro ⟨rfl, rfl⟩; exact h rfl
    have h1 : ¬ (i = 1 ∧ j = 2) := by rintro ⟨rfl, rfl⟩; exact h rfl
    simp [h0, h1]
  d_comp_d' i j k hij hjk := by
    split_ifs <;> simp_all [coefficientTwo_comp_three, coefficientThree_comp_two]

private def z : Cochain window window 1 := Cochain.mk (fun _ _ _ => 𝟙 X)
private def product : Cochain window window 2 := z.comp z rfl

private theorem sign_two : Int.negOnePow (2 : ℤ) = 1 := by
  simpa using Int.negOnePow_two_mul (1 : ℤ)
private theorem sign_three : Int.negOnePow (3 : ℤ) = -1 := by
  rw [show (3 : ℤ) = 2 + 1 by rfl, Int.negOnePow_succ, sign_two]

private theorem first_term_read :
    readerX (((z.comp (δ 1 2 z) rfl).v 0 3 rfl).hom xone) = (3 : ZMod 6) := by
  rw [Cochain.comp_v z (δ 1 2 z) rfl 0 1 3 rfl rfl,
    δ_v 1 2 rfl z 1 3 rfl 2 2 rfl rfl]
  simp only [z, Cochain.mk_v, window, sign_two, one_smul,
    Category.id_comp, Category.comp_id, zero_add, add_zero, ↓reduceIte]
  change readerX (coefficientThree.hom xone) = 3
  rw [readerX_three, readerX_one]
  norm_num
private theorem second_term_read :
    readerX ((((δ 1 2 z).comp z rfl).v 0 3 rfl).hom xone) = (5 : ZMod 6) := by
  rw [Cochain.comp_v (δ 1 2 z) z rfl 0 2 3 rfl rfl,
    δ_v 1 2 rfl z 0 2 rfl 1 1 rfl rfl]
  simp only [z, Cochain.mk_v, window, sign_two, one_smul,
    Category.id_comp, Category.comp_id, zero_add, add_zero, ↓reduceIte]
  change readerX (coefficientThree.hom xone + coefficientTwo.hom xone) = 5
  rw [map_add, readerX_three, readerX_two, readerX_one]
  norm_num
private theorem product_differential_read :
    readerX (((δ 2 3 product).v 0 3 rfl).hom xone) = (4 : ZMod 6) := by
  rw [δ_v 2 3 rfl product 0 3 rfl 2 1 rfl rfl]
  simp only [product, Cochain.comp_v z z rfl 0 1 2 rfl rfl,
    Cochain.comp_v z z rfl 1 2 3 rfl rfl, z, Cochain.mk_v, window,
    sign_three, Units.neg_smul, one_smul, Category.id_comp, Category.comp_id,
    CategoryTheory.Limits.comp_zero, CategoryTheory.Limits.zero_comp,
    zero_add, add_zero, ↓reduceIte]
  change readerX (-coefficientTwo.hom xone) = 4
  rw [map_neg, readerX_two, readerX_one]
  norm_num

private theorem product_value_one : readerX ((product.v 0 2 rfl).hom xone) = (1 : ZMod 6) := by
  change readerX xone = 1
  exact readerX_one

example : readerX ((product.v 0 2 rfl).hom xone) = (1 : ZMod 6) := product_value_one
example : product ≠ 0 := by
  intro h
  have hv := congrArg (fun w : Cochain window window 2 => readerX ((w.v 0 2 rfl).hom xone)) h
  rw [product_value_one, Cochain.zero_v, map_zero] at hv
  norm_num at hv
example : readerX (((z.comp (δ 1 2 z) rfl).v 0 3 rfl).hom xone) = (3 : ZMod 6) := first_term_read
example : readerX ((((δ 1 2 z).comp z rfl).v 0 3 rfl).hom xone) = (5 : ZMod 6) := second_term_read
example : readerX (((δ 2 3 product).v 0 3 rfl).hom xone) = (4 : ZMod 6) := product_differential_read
example : δ 2 3 product = z.comp (δ 1 2 z) rfl - (δ 1 2 z).comp z rfl := by
  simpa only [product, Int.negOnePow_one, Units.neg_smul, one_smul, sub_eq_add_neg] using
    δ_comp z z rfl 2 2 3 rfl rfl rfl
example : readerX (((δ 2 3 product).v 0 3 rfl).hom xone) ≠ (2 : ZMod 6) := by
  rw [product_differential_read]
  norm_num

end Leibniz

end MathlibExtTest.IntegralYonedaProducts
