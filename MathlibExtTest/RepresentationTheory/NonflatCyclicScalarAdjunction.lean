/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: Tsutomu Okano; assistance: Codex
module

public import MathlibExt.RepresentationTheory.Homological.CyclicScalarResolution
public import MathlibExt.CategoryTheory.Abelian.Ext.ProjectiveAdjunction
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.CyclicYonedaPeriodicity
public import MathlibExt.CategoryTheory.Abelian.Ext.ProjectiveYonedaNaturality
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.Data.ZMod.Basic

meta import Mathlib.Tactic.NormNum

/-!
# A nonflat scalar adjunction at the cyclic integral source

Scalar extension from the integers to `Z/6` sends the specified cyclic
resolution to a projective resolution, because the underlying scalar
source is projective. The resulting model retains the nonzero positive
Yoneda product and its coefficient action. The source-specific Ext
adjunction sends that product to a nonzero integral Ext class. No global
exactness of tensoring by `Z/6` is used.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
  CochainComplex CochainComplex.HomComplex

namespace MathlibExtTest.NonflatCyclicScalarAdjunction

private abbrev S := ZMod 6
private abbrev G := Rep.FiniteCyclicGroup.PositiveOrder.Group 6
private abbrev C := Rep.{0} ℤ G
private abbrev D := Rep.{0} S G
private abbrev X : C := Rep.trivial ℤ G ℤ
private abbrev Y : D := Rep.trivial S G S
private def g : G := Rep.FiniteCyclicGroup.PositiveOrder.generator 6
private theorem hg : ∀ x : G, x ∈ Subgroup.zpowers g :=
  Rep.FiniteCyclicGroup.PositiveOrder.generator_generates 6

local instance : HasExt.{0} C := CategoryTheory.hasExt_of_enoughProjectives (C := C)
local instance : HasExt.{0} D := CategoryTheory.hasExt_of_enoughProjectives (C := D)

private def scalarMap : ℤ →+* S := Int.castRingHom S
private abbrev F := Rep.scalarExtension (G := G) scalarMap
private abbrev H := Rep.scalarRestriction (G := G) scalarMap
private abbrev FX : D := F.obj X
private def sourceIso : FX ≅ Y := Rep.scalarExtensionTrivialIso (G := G) scalarMap
private def P := Rep.FiniteCyclicGroup.resolution ℤ g hg
private def Q := Rep.FiniteCyclicGroup.resolution S g hg
private def mappedQ := Rep.FiniteCyclicGroup.scalarCyclicResolution scalarMap g hg

private theorem mappedTerms (n : ℕ) : Projective (F.obj (P.complex.X n)) :=
  Rep.FiniteCyclicGroup.resolution_scalar_projective_terms scalarMap g hg n

private theorem mappedAugmentation :
    QuasiIso ((F.mapHomologicalComplex (.down ℕ)).map P.π ≫
      (HomologicalComplex.singleMapHomologicalComplex F (.down ℕ) 0).hom.app X) :=
  Rep.FiniteCyclicGroup.resolution_scalar_augmentation_quasiIso scalarMap g hg

private def adjointExt (n : ℕ) : Ext.{0} FX Y n ≃+ Ext.{0} X (H.obj Y) n :=
  (Rep.scalarAdjunction (G := G) scalarMap).extEquivAtProjectiveResolution
    P mappedTerms mappedAugmentation Y n

private theorem order_kills (a : Y) : (Fintype.card G : ℕ) • a = 0 := by
  rw [Rep.FiniteCyclicGroup.PositiveOrder.group_card 6]
  change (6 : ℕ) • (a : S) = 0
  simp [nsmul_eq_mul]

private def classOf (n : ℕ) (a : S) : Ext.{0} Y Y (n + 1) :=
  Rep.FiniteCyclicGroup.torsionCoefficientExtEquiv g hg Y order_kills n a

private def read (n : ℕ) : Ext.{0} Y Y (n + 1) ≃ₗ[S] S :=
  (Rep.FiniteCyclicGroup.torsionCoefficientExtEquiv g hg Y order_kills n).symm

private theorem read_class (n : ℕ) (a : S) : read n (classOf n a) = a :=
  LinearEquiv.symm_apply_apply _ _

private theorem class_nonzero (n : ℕ) (a : S) (ha : a ≠ 0) : classOf n a ≠ 0 := by
  intro h
  apply ha
  have hv := congrArg (read n) h
  simpa only [read_class, map_zero] using hv

private def period : Ext.{0} Y Y 2 := Rep.FiniteCyclicGroup.cyclicPeriodClass g hg

private theorem period_product (n : ℕ) (a : S) :
    period.comp (classOf n a) rfl = classOf (2 + n) a :=
  Rep.FiniteCyclicGroup.cyclicPeriodClass_comp_torsionCoefficient g hg Y order_kills n a

private def periodModel : CohomologyClass Q.cochainComplex Q.cochainComplex 2 :=
  CohomologyClass.mk (Rep.FiniteCyclicGroup.cyclicPeriodCocycle g hg)

private def oneModel : CohomologyClass Q.cochainComplex Q.cochainComplex 1 :=
  (Ext.projectiveYonedaEquiv Q Q 1).symm (classOf 0 1)

private def mappedProduct : CohomologyClass mappedQ.cochainComplex mappedQ.cochainComplex 3 :=
  (Ext.projectiveYonedaModelComparison Q Q mappedQ mappedQ 2 periodModel).comp
    (Ext.projectiveYonedaModelComparison Q Q mappedQ mappedQ 1 oneModel) rfl

private theorem mappedProduct_read :
    Ext.projectiveYonedaReader mappedQ mappedQ 3 mappedProduct = classOf 2 1 := by
  rw [mappedProduct, ← Ext.projectiveYonedaModelComparison_comp,
    Ext.projectiveYonedaModelComparison_read, Ext.projectiveYonedaReader_comp]
  have hone : Ext.projectiveYonedaReader Q Q 1 oneModel = classOf 0 1 := by
    simp only [oneModel, ← Ext.projectiveYonedaEquiv_apply, AddEquiv.apply_symm_apply]
  rw [hone]
  change period.comp (classOf 0 1) rfl = classOf 2 1
  exact period_product 0 1

private def toTensorSource (n : ℕ) (a : Ext.{0} Y Y n) : Ext.{0} FX Y n :=
  (Ext.mk₀ sourceIso.hom).comp a (zero_add n)

private theorem toTensorSource_injective (n : ℕ) : Function.Injective (toTensorSource n) := by
  intro a b hab
  have h := congrArg (fun z : Ext.{0} FX Y n => (Ext.mk₀ sourceIso.inv).comp z (zero_add n)) hab
  simpa only [toTensorSource, Ext.mk₀_comp_mk₀_assoc, sourceIso.inv_hom_id,
    Ext.mk₀_id_comp] using h

private def adjointProduct : Ext.{0} X (H.obj Y) 3 :=
  adjointExt 3 (toTensorSource 3 (Ext.projectiveYonedaReader mappedQ mappedQ 3 mappedProduct))

private theorem adjointProduct_nonzero : adjointProduct ≠ 0 := by
  intro h
  have hinput : toTensorSource 3 (classOf 2 1) = 0 := by
    apply (adjointExt 3).injective
    simpa only [adjointProduct, mappedProduct_read, map_zero] using h
  have hclass : classOf 2 1 = 0 := by
    apply toTensorSource_injective 3
    simpa only [toTensorSource, Ext.comp_zero] using hinput
  exact class_nonzero 2 1 (by norm_num) hclass

private def coefficientMap (a : S) : Y ⟶ Y := a • 𝟙 Y

private theorem coefficient_class (n : ℕ) (a b : S) :
    (classOf n a).comp (Ext.mk₀ (coefficientMap b)) (add_zero _) = classOf n (b * a) := by
  rw [coefficientMap, Ext.mk₀_smul, Ext.comp_smul, Ext.comp_mk₀_id]
  exact ((Rep.FiniteCyclicGroup.torsionCoefficientExtEquiv g hg Y order_kills n).map_smul b a).symm

private def adjointCoefficientProduct : Ext.{0} X (H.obj Y) 3 :=
  adjointExt 3 (toTensorSource 3 ((period.comp (classOf 0 1) rfl).comp
    (Ext.mk₀ (coefficientMap 2)) (add_zero _)))

private theorem adjointCoefficientProduct_nonzero : adjointCoefficientProduct ≠ 0 := by
  intro h
  have hinput : toTensorSource 3 (classOf 2 2) = 0 := by
    apply (adjointExt 3).injective
    simpa only [adjointCoefficientProduct, period_product, coefficient_class, mul_one, map_zero] using h
  have hclass : classOf 2 2 = 0 := by
    apply toTensorSource_injective 3
    simpa only [toTensorSource, Ext.comp_zero] using hinput
  exact class_nonzero 2 2 (by norm_num) hclass

example (n : ℕ) : Projective (F.obj (P.complex.X n)) := mappedTerms n
example : QuasiIso ((F.mapHomologicalComplex (.down ℕ)).map P.π ≫
    (HomologicalComplex.singleMapHomologicalComplex F (.down ℕ) 0).hom.app X) := mappedAugmentation
example : read 2 (Ext.projectiveYonedaReader mappedQ mappedQ 3 mappedProduct) = (1 : S) := by
  rw [mappedProduct_read, read_class]
example : mappedProduct ≠ 0 := by
  intro h
  have hv := congrArg (Ext.projectiveYonedaReader mappedQ mappedQ 3) h
  rw [mappedProduct_read, map_zero] at hv
  exact class_nonzero 2 1 (by norm_num) hv
example : adjointProduct ≠ 0 := adjointProduct_nonzero
example : read 2 ((period.comp (classOf 0 1) rfl).comp
    (Ext.mk₀ (coefficientMap 2)) (add_zero _)) = (2 : S) := by
  rw [period_product, coefficient_class, read_class]
  norm_num
example : adjointCoefficientProduct ≠ 0 := adjointCoefficientProduct_nonzero
example : ((period.comp (classOf 0 1) rfl).comp
    (Ext.mk₀ (coefficientMap 2)) (add_zero _)).comp
      (Ext.mk₀ (coefficientMap 3)) (add_zero _) = 0 := by
  rw [period_product, coefficient_class, coefficient_class]
  norm_num [classOf]

end MathlibExtTest.NonflatCyclicScalarAdjunction
