/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: Tsutomu Okano; assistance: Codex
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.CyclicYonedaPeriodicity
public import MathlibExt.CategoryTheory.Abelian.Ext.ProjectiveYonedaNaturality
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.RingTheory.Flat.TorsionFree

meta import Mathlib.Tactic.NormNum

/-!
# Positive Yoneda products for integral cyclic coefficients

The cyclic group of order six acts trivially on the integral coefficient
module `Z/6`. Its coefficient is nonflat over the integers. Every positive
Ext class is read by evaluating its resolution cocycle at the free
generator.

The degree-two period class has nonzero products with degree-one and
degree-two classes. Its square remains nonzero, as witnessed by a
degree-five product. Coefficient multiplication by two reads as two, and
the following multiplication by three kills that class. Source
multiplication by two and coefficient multiplication by two read as four.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
  CochainComplex CochainComplex.HomComplex

namespace MathlibExtTest.CyclicPositiveYonedaProducts

private abbrev G := Rep.FiniteCyclicGroup.PositiveOrder.Group 6
private abbrev C := Rep.{0} ℤ G
private abbrev X : C := Rep.trivial ℤ G ℤ
private abbrev Six : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 6)
private abbrev A : C := Rep.FiniteCyclicGroup.PositiveOrder.trivialCoefficientRep 6 Six
private def generator : G := Rep.FiniteCyclicGroup.PositiveOrder.generator 6
private theorem generates : ∀ g : G, g ∈ Subgroup.zpowers generator :=
  Rep.FiniteCyclicGroup.PositiveOrder.generator_generates 6

local instance : HasExt.{0} C := CategoryTheory.hasExt_of_enoughProjectives (C := C)

private theorem order_kills (a : A) : (Fintype.card G : ℕ) • a = 0 := by
  rw [Rep.FiniteCyclicGroup.PositiveOrder.group_card 6]
  change (6 : ℕ) • (a : ZMod 6) = 0
  simp [nsmul_eq_mul]

private theorem coefficient_not_flat : ¬ Module.Flat ℤ (ZMod 6) := by
  intro h
  letI : Module.Flat ℤ (ZMod 6) := h
  have h6 : (6 : ℤ) ≠ 0 := by norm_num
  have hr : IsRegular (6 : ℤ) :=
    ⟨fun _ _ h => mul_left_cancel₀ h6 h, fun _ _ h => mul_right_cancel₀ h6 h⟩
  have hi := Module.Flat.isSMulRegular_of_isRegular (M := ZMod 6) hr
  have hz : (6 : ℤ) • (1 : ZMod 6) = (6 : ℤ) • (0 : ZMod 6) := by
    norm_num [zsmul_eq_mul]
  have h1 : (1 : ZMod 6) = 0 := hi hz
  norm_num at h1

private def classOf (n : ℕ) (a : ZMod 6) : Ext.{0} X A (n + 1) :=
  Rep.FiniteCyclicGroup.torsionCoefficientExtEquiv generator generates A order_kills n a

private def read (n : ℕ) : Ext.{0} X A (n + 1) ≃ₗ[ℤ] ZMod 6 :=
  (Rep.FiniteCyclicGroup.torsionCoefficientExtEquiv generator generates A order_kills n).symm

private theorem read_class (n : ℕ) (a : ZMod 6) : read n (classOf n a) = a :=
  LinearEquiv.symm_apply_apply _ _

private theorem class_nonzero (n : ℕ) (a : ZMod 6) (ha : a ≠ 0) : classOf n a ≠ 0 := by
  intro h
  have hread := congrArg (read n) h
  apply ha
  simpa only [read_class, map_zero] using hread

private def period : Ext.{0} X X 2 :=
  Rep.FiniteCyclicGroup.cyclicPeriodClass generator generates

private theorem period_product (n : ℕ) (a : ZMod 6) :
    period.comp (classOf n a) rfl = classOf (2 + n) a :=
  Rep.FiniteCyclicGroup.cyclicPeriodClass_comp_torsionCoefficient
    generator generates A order_kills n a

private def coefficientMap (r : ℤ) : A ⟶ A :=
  (Rep.trivialFunctor ℤ G).map (r • 𝟙 Six)

private theorem coefficientMap_apply (r : ℤ) (a : ZMod 6) :
    (coefficientMap r).hom a = r • a := rfl

private theorem coefficient_class (n : ℕ) (a : ZMod 6) (r : ℤ) :
    (classOf n a).comp (Ext.mk₀ (coefficientMap r)) (add_zero _) = classOf n (r • a) := by
  rw [classOf, Rep.FiniteCyclicGroup.torsionCoefficientExtEquiv_coefficient,
    coefficientMap_apply]
  rfl

private def sourceMap (r : ℤ) : X ⟶ X := r • 𝟙 X

private theorem source_class (n : ℕ) (a : ZMod 6) (r : ℤ) :
    (Ext.mk₀ (sourceMap r)).comp (classOf n a) (zero_add _) = classOf n (r • a) := by
  rw [sourceMap, Ext.mk₀_smul, Ext.smul_comp, Ext.mk₀_id_comp]
  exact ((Rep.FiniteCyclicGroup.torsionCoefficientExtEquiv
    generator generates A order_kills n).map_smul r a).symm

private theorem period_nonzero : period ≠ 0 := by
  intro h
  have hp := period_product 0 (1 : ZMod 6)
  rw [h, Ext.zero_comp] at hp
  exact class_nonzero 2 1 (by norm_num) hp.symm

private theorem period_square_product :
    (period.comp period rfl).comp (classOf 0 1) rfl = classOf 4 1 := by
  rw [Ext.comp_assoc period period (classOf 0 1) rfl rfl rfl,
    period_product, period_product]

private theorem period_square_nonzero : period.comp period rfl ≠ 0 := by
  intro h
  have hp := period_square_product
  rw [h, Ext.zero_comp] at hp
  exact class_nonzero 4 1 (by norm_num) hp.symm

private theorem source_not_projective : ¬ Projective X := by
  intro h
  letI : Projective X := h
  exact class_nonzero 0 1 (by norm_num) (Ext.eq_zero_of_projective (classOf 0 1))

private theorem coefficient_not_injective : ¬ Injective A := by
  intro h
  letI : Injective A := h
  exact class_nonzero 0 1 (by norm_num) (Ext.eq_zero_of_injective (classOf 0 1))

example : Fintype.card G = 6 := Rep.FiniteCyclicGroup.PositiveOrder.group_card 6
example : ¬ Module.Flat ℤ (ZMod 6) := coefficient_not_flat
example : ¬ Projective X := source_not_projective
example : ¬ Injective A := coefficient_not_injective
example : classOf 0 1 ≠ 0 := class_nonzero 0 1 (by norm_num)
example : period ≠ 0 := period_nonzero

example : coefficientMap 2 ≠ 0 ∧ coefficientMap 2 ≠ 𝟙 A := by
  constructor <;> intro h
  · have hv := congrArg (fun f : A ⟶ A => f.hom (1 : ZMod 6)) h
    change (2 : ZMod 6) = 0 at hv
    norm_num at hv
  · have hv := congrArg (fun f : A ⟶ A => f.hom (1 : ZMod 6)) h
    change (2 : ZMod 6) = 1 at hv
    norm_num at hv

example : read 2 (period.comp (classOf 0 1) rfl) = (1 : ZMod 6) := by
  rw [period_product, read_class]

example : period.comp (classOf 1 1) rfl ≠ 0 := by
  rw [period_product]
  exact class_nonzero 3 1 (by norm_num)

example : read 3 (period.comp (classOf 1 1) rfl) = (1 : ZMod 6) := by
  rw [period_product, read_class]

example : read 4 ((period.comp period rfl).comp (classOf 0 1) rfl) = (1 : ZMod 6) := by
  rw [period_square_product, read_class]

example : period.comp period rfl ≠ 0 := period_square_nonzero

example : read 3 ((period.comp (classOf 1 1) rfl).comp
    (Ext.mk₀ (coefficientMap 2)) (add_zero _)) = (2 : ZMod 6) := by
  rw [period_product, coefficient_class, read_class]
  norm_num [zsmul_eq_mul]

example : ((period.comp (classOf 1 1) rfl).comp
    (Ext.mk₀ (coefficientMap 2)) (add_zero _)).comp
      (Ext.mk₀ (coefficientMap 3)) (add_zero _) = 0 := by
  rw [period_product, coefficient_class, coefficient_class]
  norm_num [zsmul_eq_mul, classOf]

example : read 3 (((Ext.mk₀ (sourceMap 2)).comp
    (period.comp (classOf 1 1) rfl) (zero_add _)).comp
      (Ext.mk₀ (coefficientMap 2)) (add_zero _)) = (4 : ZMod 6) := by
  rw [period_product, source_class, coefficient_class, read_class]
  norm_num [zsmul_eq_mul]

example (n : ℕ) (a : Ext.{0} X A (n + 1)) :
    read (2 + n) (period.comp a rfl) = read n a := by
  obtain ⟨b, rfl⟩ := (Rep.FiniteCyclicGroup.torsionCoefficientExtEquiv
    generator generates A order_kills n).surjective a
  rw [period_product, read_class, read_class]

private def Pcyclic := Rep.FiniteCyclicGroup.resolution ℤ generator generates
private def Pcanonical := ProjectiveResolution.of X
private def Qcanonical := ProjectiveResolution.of A

private def sourceComparison : ProjectiveResolution.Hom Pcanonical Pcyclic (𝟙 X) where
  hom := (ProjectiveResolution.homotopyEquiv Pcanonical Pcyclic).hom
  hom_f_zero_comp_π_f_zero := by
    have h := congrArg (fun f => f.f 0)
      (ProjectiveResolution.homotopyEquiv_hom_π Pcanonical Pcyclic)
    simpa using h

private def targetComparison : ProjectiveResolution.Hom Pcyclic Pcanonical (𝟙 X) where
  hom := (ProjectiveResolution.homotopyEquiv Pcyclic Pcanonical).hom
  hom_f_zero_comp_π_f_zero := by
    have h := congrArg (fun f => f.f 0)
      (ProjectiveResolution.homotopyEquiv_hom_π Pcyclic Pcanonical)
    simpa using h

private def periodModel : CohomologyClass Pcyclic.cochainComplex Pcyclic.cochainComplex 2 :=
  CohomologyClass.mk (Rep.FiniteCyclicGroup.cyclicPeriodCocycle generator generates)

private def changedPeriod : CohomologyClass Pcanonical.cochainComplex Pcanonical.cochainComplex 2 :=
  ((CohomologyClass.mk (Cocycle.ofHom sourceComparison.hom')).comp periodModel (zero_add 2)).comp
    (CohomologyClass.mk (Cocycle.ofHom targetComparison.hom')) (add_zero 2)

private theorem changedPeriod_compare : changedPeriod =
    Ext.projectiveYonedaModelComparison Pcyclic Pcyclic Pcanonical Pcanonical 2 periodModel :=
  (Ext.projectiveYonedaModelComparison_apply Pcyclic Pcyclic Pcanonical Pcanonical
    sourceComparison targetComparison 2 periodModel).symm

private theorem changedPeriod_read :
    Ext.projectiveYonedaReader Pcanonical Pcanonical 2 changedPeriod = period := by
  rw [changedPeriod_compare, Ext.projectiveYonedaModelComparison_read]
  rfl

private def oneModel : CohomologyClass Pcyclic.cochainComplex Qcanonical.cochainComplex 1 :=
  (Ext.projectiveYonedaEquiv Pcyclic Qcanonical 1).symm (classOf 0 1)

private theorem oneModel_read : Ext.projectiveYonedaReader Pcyclic Qcanonical 1 oneModel =
    classOf 0 1 := by
  simp only [oneModel, ← Ext.projectiveYonedaEquiv_apply, AddEquiv.apply_symm_apply]

example : read 2 (Ext.projectiveYonedaReader Pcanonical Qcanonical 3
    (changedPeriod.comp
      (Ext.projectiveYonedaModelComparison Pcyclic Qcanonical Pcanonical Qcanonical 1 oneModel)
        rfl)) = (1 : ZMod 6) := by
  rw [changedPeriod_compare, ← Ext.projectiveYonedaModelComparison_comp,
    Ext.projectiveYonedaModelComparison_read, Ext.projectiveYonedaReader_comp, oneModel_read]
  change read 2 (period.comp (classOf 0 1) rfl) = 1
  rw [period_product, read_class]

example : changedPeriod ≠ 0 := by
  intro h
  have hv := congrArg (Ext.projectiveYonedaReader Pcanonical Pcanonical 2) h
  rw [changedPeriod_read, map_zero] at hv
  exact period_nonzero hv

end MathlibExtTest.CyclicPositiveYonedaProducts
