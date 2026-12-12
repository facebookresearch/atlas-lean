/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.RegularElementExtNaturality
public import MathlibExt.Algebra.Category.ModuleCat.RegularElementExtFunctor
public import MathlibExt.Algebra.Homology.DerivedCategory.BoundedUnboundedExtOne
public import MathlibExt.Algebra.Homology.DerivedCategory.BoundedUnboundedNaturality
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum

/-!
# Integral coefficient and source transport in first Ext

The principal integral quotient by six is a nonflat coefficient. Reduction
from the regular integral module carries the first Ext class of one to the
class of one with this coefficient. Multiplication by two on the regular
coefficient carries it to two. Source multiplication by three acts as three.

The standard contravariant connecting map takes the degree-zero representative
one to minus one, read as five modulo six. Its coefficient-transformed route
has value four. The bounded and total right-derived comparison uses the
computing units on injective resolutions and respects the induced source
transformations and coefficient maps.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace MathlibExtTest.IntegralCyclicExtNaturality

private abbrev C := ModuleCat.{0} ℤᵐᵒᵖ
private abbrev D := AddCommGrpCat.{0}
private abbrev A : C := ModuleCat.RegularElement.rightRegular.{0, 0} ℤ
private abbrev X : C := ModuleCat.RegularElement.quotient.{0, 0} ℤ 6
private abbrev d6 : A ⟶ A := ModuleCat.RegularElement.leftMultiplication.{0, 0} ℤ 6
private abbrev q : A ⟶ X := cokernel.π d6
private def one : A := ULift.up (MulOpposite.op (1 : ℤ))
private def xone : X := q.hom one

private instance derivedC : HasDerivedCategory.{1} C := HasDerivedCategory.standard C
private instance derivedD : HasDerivedCategory.{1} D := HasDerivedCategory.standard D

private theorem six_regular : IsLeftRegular (6 : ℤ) := by
  intro x y h
  exact mul_left_cancel₀ (by norm_num : (6 : ℤ) ≠ 0) h

private def modSix : A →+ ZMod 6 where
  toFun m := (m.down.unop : ZMod 6)
  map_zero' := rfl
  map_add' x y := by
    change ((x.down.unop + y.down.unop : ℤ) : ZMod 6) = _
    exact Int.cast_add _ _

private abbrev relationSubmodule := d6.hom.range

private theorem relation_in_modSix_kernel : relationSubmodule.toAddSubgroup ≤ modSix.ker := by
  rintro y ⟨x, rfl⟩
  change ((6 * x.down.unop : ℤ) : ZMod 6) = 0
  rw [Int.cast_mul]
  norm_num

private def quotientReader : A ⧸ relationSubmodule →+ ZMod 6 :=
  QuotientAddGroup.lift relationSubmodule.toAddSubgroup modSix relation_in_modSix_kernel

private def readerX : X →+ ZMod 6 :=
  quotientReader.comp (ModuleCat.cokernelIsoRangeQuotient d6).hom.hom.toAddMonoidHom

private theorem readerX_one : readerX xone = (1 : ZMod 6) := by
  have h := ConcreteCategory.congr_hom
    (ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom (f := d6)) one
  change (ModuleCat.cokernelIsoRangeQuotient d6).hom.hom xone =
    relationSubmodule.mkQ one at h
  change quotientReader ((ModuleCat.cokernelIsoRangeQuotient d6).hom.hom xone) = 1
  rw [h]
  change modSix one = 1
  simp [modSix, one]

private theorem xone_ne_zero : xone ≠ 0 := by
  intro h
  have hr := congrArg readerX h
  rw [readerX_one, map_zero] at hr
  norm_num at hr

private theorem d6_is_coefficient_action (m : A) :
    d6.hom m = MulOpposite.op (6 : ℤ) • m := by
  apply ULift.ext
  apply MulOpposite.unop_injective
  change 6 * m.down.unop = m.down.unop * 6
  exact mul_comm _ _

private theorem six_smul_X (m : X) : MulOpposite.op (6 : ℤ) • m = 0 := by
  obtain ⟨a, rfl⟩ := (ModuleCat.epi_iff_surjective q).1 inferInstance m
  have h := ConcreteCategory.congr_hom (cokernel.condition d6) a
  change q.hom (d6.hom a) = 0 at h
  rw [d6_is_coefficient_action, q.hom.map_smul] at h
  exact h

private theorem coefficient_X_not_flat : ¬ Module.Flat ℤᵐᵒᵖ X := by
  intro h
  letI : Module.Flat ℤᵐᵒᵖ X := h
  have h6 : (MulOpposite.op (6 : ℤ) : ℤᵐᵒᵖ) ≠ 0 := by
    intro h0
    have h6 := congrArg MulOpposite.unop h0
    norm_num at h6
  have hr : IsRegular (MulOpposite.op (6 : ℤ) : ℤᵐᵒᵖ) :=
    ⟨fun _ _ h => mul_left_cancel₀ h6 h, fun _ _ h => mul_right_cancel₀ h6 h⟩
  have hi := Module.Flat.isSMulRegular_of_isRegular (M := X) hr
  have hx : MulOpposite.op (6 : ℤ) • xone = MulOpposite.op (6 : ℤ) • (0 : X) := by
    rw [six_smul_X, smul_zero]
  exact xone_ne_zero (hi hx)

private abbrev actionA := AddCommGrpCat.ofHom
  (ModuleCat.RegularElement.coefficientRightAction ℤ 6 A)
private abbrev actionX := AddCommGrpCat.ofHom
  (ModuleCat.RegularElement.coefficientRightAction ℤ 6 X)

private theorem modSix_actionA : actionA ≫ AddCommGrpCat.ofHom modSix = 0 := by
  apply AddCommGrpCat.ext
  intro m
  change ((m.down.unop * 6 : ℤ) : ZMod 6) = 0
  rw [Int.cast_mul]
  norm_num

private theorem readerX_actionX : actionX ≫ AddCommGrpCat.ofHom readerX = 0 := by
  apply AddCommGrpCat.ext
  intro m
  change readerX (MulOpposite.op (6 : ℤ) • m) = 0
  rw [six_smul_X, map_zero]

private def readerA : AddCommGrpCat.of (Ext.{0} X A 1) ⟶ AddCommGrpCat.of (ZMod 6) :=
  (ModuleCat.RegularElement.quotientExtOneIso ℤ A 6 six_regular).hom ≫
    cokernel.desc actionA (AddCommGrpCat.ofHom modSix) modSix_actionA

private def readerXX : AddCommGrpCat.of (Ext.{0} X X 1) ⟶ AddCommGrpCat.of (ZMod 6) :=
  (ModuleCat.RegularElement.quotientExtOneIso ℤ X 6 six_regular).hom ≫
    cokernel.desc actionX (AddCommGrpCat.ofHom readerX) readerX_actionX

private def eA : Ext.{0} X A 1 :=
  ModuleCat.RegularElement.quotientExtOneClass ℤ A 6 six_regular one
private def eX : Ext.{0} X X 1 :=
  ModuleCat.RegularElement.quotientExtOneClass ℤ X 6 six_regular xone

private theorem readerA_class (m : A) :
    readerA.hom (ModuleCat.RegularElement.quotientExtOneClass ℤ A 6 six_regular m) =
      modSix m := by
  change (cokernel.desc actionA (AddCommGrpCat.ofHom modSix) modSix_actionA).hom
    ((ModuleCat.RegularElement.quotientExtOneIso ℤ A 6 six_regular).hom.hom _) = _
  rw [ModuleCat.RegularElement.quotientExtOneIso_class]
  exact ConcreteCategory.congr_hom (cokernel.π_desc _ _ _) m

private theorem readerXX_class (m : X) :
    readerXX.hom (ModuleCat.RegularElement.quotientExtOneClass ℤ X 6 six_regular m) =
      readerX m := by
  change (cokernel.desc actionX (AddCommGrpCat.ofHom readerX) readerX_actionX).hom
    ((ModuleCat.RegularElement.quotientExtOneIso ℤ X 6 six_regular).hom.hom _) = _
  rw [ModuleCat.RegularElement.quotientExtOneIso_class]
  exact ConcreteCategory.congr_hom (cokernel.π_desc _ _ _) m

private theorem readerA_one : readerA.hom eA = (1 : ZMod 6) := by
  rw [readerA_class]
  simp [modSix, one]

private theorem readerXX_one : readerXX.hom eX = (1 : ZMod 6) :=
  (readerXX_class xone).trans readerX_one

private theorem eA_ne_zero : eA ≠ 0 := by
  intro h
  have hr := congrArg readerA.hom h
  rw [readerA_one, map_zero] at hr
  norm_num at hr

private theorem coefficient_reduction :
    ((extFunctorObj X 1).map q).hom eA = eX :=
  ModuleCat.RegularElement.quotientExtOneClass_postcomp ℤ 6 six_regular q one

private def coefficientTwo : A ⟶ A := (2 : ℤ) • 𝟙 A

private theorem coefficient_two_value :
    readerA.hom (((extFunctorObj X 1).map coefficientTwo).hom eA) = (2 : ZMod 6) := by
  rw [ModuleCat.RegularElement.quotientExtOneClass_postcomp, readerA_class]
  change modSix ((2 : ℤ) • one) = 2
  rw [map_zsmul]
  norm_num [modSix, one]

private def sourceThree : X ⟶ X :=
  ModuleCat.RegularElement.quotientMap.{0, 0} ℤ 6 6 3 3 (by norm_num)

private theorem source_three_value :
    readerA.hom ((((extFunctor 1).map sourceThree.op).app A).hom eA) = (3 : ZMod 6) := by
  rw [ModuleCat.RegularElement.quotientExtOneClass_precomp, readerA_class]
  change ((one.down.unop * 3 : ℤ) : ZMod 6) = 3
  norm_num [one]

private abbrev hS := ModuleCat.RegularElement.sequence_shortExact.{0, 0} ℤ 6 six_regular
private def connectingOne : Ext.{0} X A 1 :=
  Ext.δ hS 0 1 rfl (Ext.mk₀ (ModuleCat.RegularElement.regularHomFrom ℤ A one))

private theorem connecting_minus_one : connectingOne = -eA := by
  simp [connectingOne, Ext.δ_apply, Units.smul_def, eA,
    ModuleCat.RegularElement.quotientExtOneClass]

private theorem connecting_value : readerA.hom connectingOne = (5 : ZMod 6) := by
  rw [connecting_minus_one, map_neg, readerA_one]
  norm_num

private theorem connecting_coefficient_two_value :
    readerA.hom (((extFunctorObj X 1).map coefficientTwo).hom connectingOne) =
      (4 : ZMod 6) := by
  rw [connecting_minus_one, map_neg, map_neg, coefficient_two_value]
  norm_num

private abbrev F : C ⥤ D := BoundedUnboundedExtOne.homFunctor X

private theorem F_not_preserves_epimorphisms : ¬ F.PreservesEpimorphisms := by
  intro h
  letI : F.PreservesEpimorphisms := h
  letI : Projective X :=
    { factors := fun {M N} f g _ => by
        obtain ⟨u, hu⟩ :=
          ((AddCommGrpCat.epi_iff_surjective (F.map g)).1 inferInstance) (f : F.obj N)
        exact ⟨(u : X ⟶ M), hu⟩ }
  exact eA_ne_zero (Ext.eq_zero_of_projective eA)

private abbrev ordinaryIsoA := (Abelian.rightDerivedCoyonedaIsoExtFunctorObj X 1).app A
private abbrev ordinaryIsoX := (Abelian.rightDerivedCoyonedaIsoExtFunctorObj X 1).app X
private def ordinaryClassA := ordinaryIsoA.inv.hom eA
private def ordinaryReaderX := ordinaryIsoX.hom ≫ readerXX

private theorem ordinary_nonflat_coefficient_value :
    ordinaryReaderX.hom (((F.rightDerived 1).map q).hom ordinaryClassA) = (1 : ZMod 6) := by
  have hn := (Abelian.rightDerivedCoyonedaIsoExtFunctorObj X 1).hom.naturality q
  have h := ConcreteCategory.congr_hom hn ordinaryClassA
  have hi := ConcreteCategory.congr_hom ordinaryIsoA.inv_hom_id eA
  change ordinaryIsoX.hom.hom (((F.rightDerived 1).map q).hom ordinaryClassA) =
    ((extFunctorObj X 1).map q).hom (ordinaryIsoA.hom.hom ordinaryClassA) at h
  rw [hi, coefficient_reduction] at h
  exact (congrArg readerXX.hom h).trans readerXX_one

private abbrev P := BoundedUnboundedExtOne.single A
private abbrev PX := BoundedUnboundedExtOne.single X
private abbrev RA := injectiveResolution A
private abbrev RX := injectiveResolution X
private def replacements (K : CochainComplex C ℤ) :=
  CochainComplex.exists_quasiIso_isKInjective_of_isGrothendieckAbelian (C := C) K
private abbrev T := F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh
private abbrev RF := T.totalRightDerived DerivedCategory.Qh
  (HomotopyCategory.quasiIso C (.up ℤ))
private abbrev α := T.totalRightDerivedUnit DerivedCategory.Qh
  (HomotopyCategory.quasiIso C (.up ℤ))
private abbrev H := DerivedCategory.homologyFunctor D (1 : ℤ)
private abbrev comparison := F.rightDerivedFunctorPlusTotalIso

private def bA := BoundedUnboundedExtOne.boundedClass X RA eA
private def uA := BoundedUnboundedExtOne.unboundedClass X replacements RF α RA eA
private def bX := BoundedUnboundedExtOne.boundedClass X RX eX
private def uX := BoundedUnboundedExtOne.unboundedClass X replacements RF α RX eX

private def boundedReaderA := (BoundedUnboundedExtOne.boundedIso X RA).hom ≫ readerA
private def totalReaderA :=
  (BoundedUnboundedExtOne.unboundedIso X replacements RF α RA).hom ≫ readerA
private def boundedReaderX := (BoundedUnboundedExtOne.boundedIso X RX).hom ≫ readerXX
private def totalReaderX :=
  (BoundedUnboundedExtOne.unboundedIso X replacements RF α RX).hom ≫ readerXX

private theorem bounded_reader_one : boundedReaderA.hom bA = (1 : ZMod 6) := by
  have h := ConcreteCategory.congr_hom (BoundedUnboundedExtOne.boundedIso X RA).inv_hom_id eA
  exact (congrArg readerA.hom h).trans readerA_one

private theorem total_reader_one : totalReaderA.hom uA = (1 : ZMod 6) := by
  have h := ConcreteCategory.congr_hom
    (BoundedUnboundedExtOne.unboundedIso X replacements RF α RA).inv_hom_id eA
  exact (congrArg readerA.hom h).trans readerA_one

private theorem nonflat_bounded_reader_one : boundedReaderX.hom bX = (1 : ZMod 6) := by
  have h := ConcreteCategory.congr_hom (BoundedUnboundedExtOne.boundedIso X RX).inv_hom_id eX
  exact (congrArg readerXX.hom h).trans readerXX_one

private theorem nonflat_total_reader_one : totalReaderX.hom uX = (1 : ZMod 6) := by
  have h := ConcreteCategory.congr_hom
    (BoundedUnboundedExtOne.unboundedIso X replacements RF α RX).inv_hom_id eX
  exact (congrArg readerXX.hom h).trans readerXX_one

private theorem comparison_A : (H.map (comparison.hom.app (DerivedCategory.Plus.Q.obj P))).hom bA = uA :=
  BoundedUnboundedExtOne.comparison_class X replacements RF α RA eA

private theorem comparison_X : (H.map (comparison.hom.app (DerivedCategory.Plus.Q.obj PX))).hom bX = uX :=
  BoundedUnboundedExtOne.comparison_class X replacements RF α RX eX

private def reductionComplex : P ⟶ PX :=
  ObjectProperty.homMk ((CochainComplex.singleFunctor C 0).map q)

private def coefficientComplexTwo : P ⟶ P := (2 : ℤ) • 𝟙 P
private def boundedMapTwo :=
  (F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι).map
    (DerivedCategory.Plus.Q.map coefficientComplexTwo)
private def totalMapTwo :=
  (DerivedCategory.Plus.ι ⋙ RF).map (DerivedCategory.Plus.Q.map coefficientComplexTwo)

private theorem coefficientComplexTwo_single :
    coefficientComplexTwo =
      ObjectProperty.homMk ((CochainComplex.singleFunctor C 0).map coefficientTwo) := by
  apply ObjectProperty.hom_ext
  simp only [coefficientComplexTwo, coefficientTwo, Functor.map_zsmul, Functor.map_id]
  rfl

private theorem boundedMapTwo_homology :
    H.map boundedMapTwo = (2 : ℤ) • 𝟙 _ := by
  simp only [boundedMapTwo, coefficientComplexTwo, Functor.map_zsmul, Functor.map_id]

private theorem comparison_reader_A :
    H.map (comparison.hom.app (DerivedCategory.Plus.Q.obj P)) ≫ totalReaderA =
      boundedReaderA := by
  have h := congrArg (fun f => f ≫ readerA)
    (BoundedUnboundedExtOne.comparison_reader X replacements RF α RA)
  simpa only [Category.assoc] using h

private theorem bounded_coefficient_two_value :
    boundedReaderA.hom ((H.map boundedMapTwo).hom bA) = (2 : ZMod 6) := by
  rw [boundedMapTwo_homology]
  change boundedReaderA.hom ((2 : ℤ) • bA) = 2
  rw [map_zsmul, bounded_reader_one]
  norm_num

private theorem total_coefficient_two_value :
    totalReaderA.hom ((H.map totalMapTwo).hom uA) = (2 : ZMod 6) := by
  have hn := congrArg H.map
    (comparison.hom.naturality (DerivedCategory.Plus.Q.map coefficientComplexTwo))
  simp only [Functor.map_comp] at hn
  have h := ConcreteCategory.congr_hom hn bA
  change (H.map (comparison.hom.app (DerivedCategory.Plus.Q.obj P))).hom
      ((H.map boundedMapTwo).hom bA) =
    (H.map totalMapTwo).hom
      ((H.map (comparison.hom.app (DerivedCategory.Plus.Q.obj P))).hom bA) at h
  rw [comparison_A] at h
  have hr := ConcreteCategory.congr_hom comparison_reader_A ((H.map boundedMapTwo).hom bA)
  exact (congrArg totalReaderA.hom h).symm.trans (hr.trans bounded_coefficient_two_value)

private theorem leftMultiplication_integer (n : ℤ) :
    ModuleCat.RegularElement.leftMultiplication.{0, 0} ℤ n = (n : ℤ) • 𝟙 A := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  apply ULift.ext
  apply MulOpposite.unop_injective
  change n * m.down.unop = n • m.down.unop
  exact (Int.smul_eq_mul n m.down.unop).symm

private theorem sourceThree_scalar : sourceThree = (3 : ℤ) • 𝟙 X := by
  apply (cancel_epi q).1
  change q ≫ ModuleCat.RegularElement.quotientMap.{0, 0} ℤ 6 6 3 3 (by norm_num) =
    q ≫ (3 : ℤ) • 𝟙 X
  rw [ModuleCat.RegularElement.quotientMap_π, leftMultiplication_integer]
  simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    Category.id_comp, Category.comp_id]

private def sourceTransform : F ⟶ F := preadditiveCoyoneda.map sourceThree.op

private theorem sourceTransform_scalar : sourceTransform = (3 : ℤ) • 𝟙 F := by
  ext Y
  apply AddCommGrpCat.ext
  intro f
  change sourceThree ≫ (f : X ⟶ Y) = (3 : ℤ) • f
  rw [sourceThree_scalar, Preadditive.zsmul_comp, Category.id_comp]

private theorem boundedSourceTransform_scalar :
    sourceTransform.rightDerivedFunctorPlus = (3 : ℤ) • 𝟙 F.rightDerivedFunctorPlus := by
  rw [sourceTransform_scalar]
  change (NatTrans.rightDerivedFunctorPlusAddMonoidHom (F₁ := F) (F₂ := F))
      ((3 : ℤ) • 𝟙 F) = _
  rw [map_zsmul, NatTrans.rightDerivedFunctorPlus_id]

private def boundedSourceMapThree := (DerivedCategory.Plus.ι (C := D)).map
  (sourceTransform.rightDerivedFunctorPlus.app (DerivedCategory.Plus.Q.obj P))
private def totalSourceMapThree :=
  (BoundedUnboundedNaturality.totalMap sourceTransform).app (DerivedCategory.Plus.Q.obj P).obj

private theorem boundedSourceMapThree_homology :
    H.map boundedSourceMapThree = (3 : ℤ) • 𝟙 _ := by
  unfold boundedSourceMapThree
  rw [boundedSourceTransform_scalar]
  change H.map ((DerivedCategory.Plus.ι (C := D)).map ((3 : ℤ) • 𝟙 _)) = _
  rw [Functor.map_zsmul, Functor.map_id, Functor.map_zsmul, Functor.map_id]

private theorem bounded_source_three_value :
    boundedReaderA.hom ((H.map boundedSourceMapThree).hom bA) = (3 : ZMod 6) := by
  rw [boundedSourceMapThree_homology]
  change boundedReaderA.hom ((3 : ℤ) • bA) = 3
  rw [map_zsmul, bounded_reader_one]
  norm_num

private theorem total_source_three_value :
    totalReaderA.hom ((H.map totalSourceMapThree).hom uA) = (3 : ZMod 6) := by
  have hn := BoundedUnboundedNaturality.comparison_naturality_homology
    sourceTransform (DerivedCategory.Plus.Q.obj P) 1
  have h := ConcreteCategory.congr_hom hn bA
  change (H.map (comparison.hom.app (DerivedCategory.Plus.Q.obj P))).hom
      ((H.map boundedSourceMapThree).hom bA) =
    (H.map totalSourceMapThree).hom
      ((H.map (comparison.hom.app (DerivedCategory.Plus.Q.obj P))).hom bA) at h
  rw [comparison_A] at h
  have hr := ConcreteCategory.congr_hom comparison_reader_A ((H.map boundedSourceMapThree).hom bA)
  exact (congrArg totalReaderA.hom h).symm.trans (hr.trans bounded_source_three_value)

private def bConnecting := BoundedUnboundedExtOne.boundedClass X RA connectingOne
private def uConnecting :=
  BoundedUnboundedExtOne.unboundedClass X replacements RF α RA connectingOne

private theorem bounded_connecting_value : boundedReaderA.hom bConnecting = (5 : ZMod 6) := by
  have h := ConcreteCategory.congr_hom
    (BoundedUnboundedExtOne.boundedIso X RA).inv_hom_id connectingOne
  exact (congrArg readerA.hom h).trans connecting_value

private theorem total_connecting_value : totalReaderA.hom uConnecting = (5 : ZMod 6) := by
  have h := ConcreteCategory.congr_hom
    (BoundedUnboundedExtOne.unboundedIso X replacements RF α RA).inv_hom_id connectingOne
  exact (congrArg readerA.hom h).trans connecting_value

private theorem comparison_connecting :
    (H.map (comparison.hom.app (DerivedCategory.Plus.Q.obj P))).hom bConnecting =
      uConnecting :=
  BoundedUnboundedExtOne.comparison_class X replacements RF α RA connectingOne

private theorem bounded_connecting_coefficient_two_value :
    boundedReaderA.hom ((H.map boundedMapTwo).hom bConnecting) = (4 : ZMod 6) := by
  rw [boundedMapTwo_homology]
  change boundedReaderA.hom ((2 : ℤ) • bConnecting) = 4
  rw [map_zsmul, bounded_connecting_value]
  norm_num

private theorem total_connecting_coefficient_two_value :
    totalReaderA.hom ((H.map totalMapTwo).hom uConnecting) = (4 : ZMod 6) := by
  have hn := congrArg H.map
    (comparison.hom.naturality (DerivedCategory.Plus.Q.map coefficientComplexTwo))
  simp only [Functor.map_comp] at hn
  have h := ConcreteCategory.congr_hom hn bConnecting
  change (H.map (comparison.hom.app (DerivedCategory.Plus.Q.obj P))).hom
      ((H.map boundedMapTwo).hom bConnecting) =
    (H.map totalMapTwo).hom
      ((H.map (comparison.hom.app (DerivedCategory.Plus.Q.obj P))).hom bConnecting) at h
  rw [comparison_connecting] at h
  have hr := ConcreteCategory.congr_hom comparison_reader_A
    ((H.map boundedMapTwo).hom bConnecting)
  exact (congrArg totalReaderA.hom h).symm.trans
    (hr.trans bounded_connecting_coefficient_two_value)

private theorem regularHomFrom_one : ModuleCat.RegularElement.regularHomFrom ℤ A one = 𝟙 A := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply ULift.ext
  change x.down * MulOpposite.op (1 : ℤ) = x.down
  exact mul_one _

private def coefficientConnecting : Ext.{0} X A 1 :=
  hS.extClass.postcomp X rfl (Ext.mk₀ (𝟙 X))

private theorem coefficientConnecting_eq : coefficientConnecting = eA := by
  simp only [coefficientConnecting, Ext.mk₀_id_comp]
  unfold eA ModuleCat.RegularElement.quotientExtOneClass
  rw [regularHomFrom_one, Ext.comp_mk₀_id]

private abbrev X2 : C := ModuleCat.RegularElement.quotient.{0, 0} ℤ 2
private theorem two_regular : IsLeftRegular (2 : ℤ) := by
  intro x y h
  exact mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) h
private def reductionSixToTwo : X ⟶ X2 :=
  ModuleCat.RegularElement.quotientMap.{0, 0} ℤ 2 6 3 1 (by norm_num)
private def classTwo : Ext.{0} X2 A 1 :=
  ModuleCat.RegularElement.quotientExtOneClass ℤ A 2 two_regular one

private theorem change_principal_source_value :
    readerA.hom ((((extFunctor 1).map reductionSixToTwo.op).app A).hom classTwo) =
      (3 : ZMod 6) := by
  rw [ModuleCat.RegularElement.quotientExtOneClass_precomp, readerA_class]
  change ((one.down.unop * 3 : ℤ) : ZMod 6) = 3
  norm_num [one]

private abbrev ordinaryIsoTwo := (Abelian.rightDerivedCoyonedaIsoExtFunctorObj X2 1).app A
private def ordinaryClassTwo := ordinaryIsoTwo.inv.hom classTwo
private def ordinaryReaderA := ordinaryIsoA.hom ≫ readerA
private def changeSourceTransform := preadditiveCoyoneda.map reductionSixToTwo.op

private theorem ordinary_change_source_value :
    ordinaryReaderA.hom
      (((NatTrans.rightDerived changeSourceTransform 1).app A).hom ordinaryClassTwo) =
        (3 : ZMod 6) := by
  have hn := NatTrans.congr_app
    (DerivedCoyoneda.rightDerivedCoyonedaIsoExtFunctorObj_source_naturality
      reductionSixToTwo 1) A
  have h := ConcreteCategory.congr_hom hn ordinaryClassTwo
  have hi := ConcreteCategory.congr_hom ordinaryIsoTwo.inv_hom_id classTwo
  change ordinaryIsoA.hom.hom
      (((NatTrans.rightDerived changeSourceTransform 1).app A).hom ordinaryClassTwo) =
    (((extFunctor 1).map reductionSixToTwo.op).app A).hom
      (ordinaryIsoTwo.hom.hom ordinaryClassTwo) at h
  rw [hi] at h
  exact (congrArg readerA.hom h).trans change_principal_source_value

example : ¬ Module.Flat ℤᵐᵒᵖ X := coefficient_X_not_flat
example : ¬ F.PreservesEpimorphisms := F_not_preserves_epimorphisms
example : ((extFunctorObj X 1).map q).hom eA = eX := coefficient_reduction
example : readerXX.hom (((extFunctorObj X 1).map q).hom eA) = (1 : ZMod 6) := by
  rw [coefficient_reduction]
  exact readerXX_one
example : ordinaryReaderX.hom (((F.rightDerived 1).map q).hom ordinaryClassA) =
    (1 : ZMod 6) := ordinary_nonflat_coefficient_value
example : readerA.hom (((extFunctorObj X 1).map coefficientTwo).hom eA) = (2 : ZMod 6) :=
  coefficient_two_value
example : readerA.hom ((((extFunctor 1).map sourceThree.op).app A).hom eA) = (3 : ZMod 6) :=
  source_three_value
example : readerA.hom connectingOne = (5 : ZMod 6) := connecting_value
example : readerA.hom coefficientConnecting = (1 : ZMod 6) := by
  rw [coefficientConnecting_eq]
  exact readerA_one
example : readerA.hom ((((extFunctor 1).map reductionSixToTwo.op).app A).hom classTwo) =
    (3 : ZMod 6) := change_principal_source_value
example : ordinaryReaderA.hom
    (((NatTrans.rightDerived changeSourceTransform 1).app A).hom ordinaryClassTwo) =
      (3 : ZMod 6) := ordinary_change_source_value
example : readerA.hom (((extFunctorObj X 1).map coefficientTwo).hom connectingOne) = (4 : ZMod 6) :=
  connecting_coefficient_two_value
example : boundedReaderA.hom bA = (1 : ZMod 6) := bounded_reader_one
example : totalReaderA.hom uA = (1 : ZMod 6) := total_reader_one
example : totalReaderA.hom ((H.map (comparison.hom.app (DerivedCategory.Plus.Q.obj P))).hom bA) =
    (1 : ZMod 6) := by rw [comparison_A]; exact total_reader_one
example : boundedReaderX.hom bX = (1 : ZMod 6) := nonflat_bounded_reader_one
example : totalReaderX.hom ((H.map (comparison.hom.app (DerivedCategory.Plus.Q.obj PX))).hom bX) =
    (1 : ZMod 6) := by rw [comparison_X]; exact nonflat_total_reader_one
example : coefficientComplexTwo =
    ObjectProperty.homMk ((CochainComplex.singleFunctor C 0).map coefficientTwo) :=
  coefficientComplexTwo_single
example : boundedReaderA.hom ((H.map boundedMapTwo).hom bA) = (2 : ZMod 6) :=
  bounded_coefficient_two_value
example : totalReaderA.hom ((H.map totalMapTwo).hom uA) = (2 : ZMod 6) :=
  total_coefficient_two_value
example : boundedReaderA.hom ((H.map boundedSourceMapThree).hom bA) = (3 : ZMod 6) :=
  bounded_source_three_value
example : totalReaderA.hom ((H.map totalSourceMapThree).hom uA) = (3 : ZMod 6) :=
  total_source_three_value
example : boundedReaderA.hom bConnecting = (5 : ZMod 6) := bounded_connecting_value
example : totalReaderA.hom
    ((H.map (comparison.hom.app (DerivedCategory.Plus.Q.obj P))).hom bConnecting) =
      (5 : ZMod 6) := by
  rw [comparison_connecting]
  exact total_connecting_value
example : boundedReaderA.hom ((H.map boundedMapTwo).hom bConnecting) = (4 : ZMod 6) :=
  bounded_connecting_coefficient_two_value
example : totalReaderA.hom ((H.map totalMapTwo).hom uConnecting) = (4 : ZMod 6) :=
  total_connecting_coefficient_two_value
example :
    H.map ((F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι).map
        (DerivedCategory.Plus.Q.map reductionComplex)) ≫
      H.map (comparison.hom.app (DerivedCategory.Plus.Q.obj PX)) =
    H.map (comparison.hom.app (DerivedCategory.Plus.Q.obj P)) ≫
      H.map ((DerivedCategory.Plus.ι ⋙ RF).map (DerivedCategory.Plus.Q.map reductionComplex)) := by
  have h := congrArg H.map (comparison.hom.naturality (DerivedCategory.Plus.Q.map reductionComplex))
  simpa only [Functor.map_comp] using h

end MathlibExtTest.IntegralCyclicExtNaturality
