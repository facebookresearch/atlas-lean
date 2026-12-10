/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Abelian.Ext.RepresentedUniverseMaps
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Noncommuting represented source maps and nonflat coefficients

The representing module is $\mathbb Z^2$. Its swap and shear give two actual natural
transformations of $\operatorname{Hom}(\mathbb Z^2,-)$; their composition is read in the reverse
source order. The canonical degree-zero derived-Hom comparison and native derived natural
transformations retain these integer matrix values. Reduction to $\mathbb Z/2$ supplies a
nonflat coefficient module and a nonzero coefficient class whose source-transformed value is
distinct. None of these maps or values is supplied as an expected comparison hypothesis.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct

namespace MathlibExtTest.Ext.RepresentedTransformationInteger

private abbrev C := ModuleCat.{0} ℤ
private abbrev Z : C := ModuleCat.of ℤ (ℤ × ℤ)
private abbrev N : C := ModuleCat.of ℤ (ZMod 2)
private abbrev G : C ⥤ AddCommGrpCat.{0} := preadditiveCoyoneda.obj (op Z)

private def representation : AdditiveHomRepresentation Z G where
  equiv Q := AddEquiv.refl (Z ⟶ Q)
  naturality _ _ := rfl

private def swap : Z ⟶ Z := ModuleCat.ofHom
  { toFun := fun x => (x.2, x.1)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

private def shear : Z ⟶ Z := ModuleCat.ofHom
  { toFun := fun x => (x.1 + x.2, x.2)
    map_add' x y := by
      apply Prod.ext
      · change (x.1 + y.1) + (x.2 + y.2) = (x.1 + x.2) + (y.1 + y.2)
        ring
      · rfl
    map_smul' r x := by
      change (r * x.1 + r * x.2, r * x.2) = (r * (x.1 + x.2), r * x.2)
      rw [mul_add] }

private def η : G ⟶ G := representation.sourceTransformation representation swap
private def θ : G ⟶ G := representation.sourceTransformation representation shear

private lemma swap_ne_id : swap ≠ 𝟙 Z := by
  intro h
  have hv := ConcreteCategory.congr_hom h ((1, 0) : ℤ × ℤ)
  change ((0, 1) : ℤ × ℤ) = (1, 0) at hv
  exact (by norm_num : (0 : ℤ) ≠ 1) (congrArg Prod.fst hv)

private lemma orders_distinct : shear ≫ swap ≠ swap ≫ shear := by
  intro h
  have hv := ConcreteCategory.congr_hom h ((0, 1) : ℤ × ℤ)
  change ((1, 1) : ℤ × ℤ) = (1, 0) at hv
  exact (by norm_num : (1 : ℤ) ≠ 0) (congrArg Prod.snd hv)

private lemma η_ne_id : η ≠ 𝟙 G := by
  intro h
  have hs := congrArg (representation.representingMap representation) h
  rw [η, representation.representingMap_sourceTransformation,
    representation.representingMap_id] at hs
  exact swap_ne_id hs

private def coefficientMap : Z ⟶ N := ModuleCat.ofHom
  ((Int.castAddHom (ZMod 2)).toIntLinearMap.comp (LinearMap.fst ℤ ℤ ℤ))

private lemma coefficientMap_nonzero : coefficientMap ≠ 0 := by
  intro h
  have hv := ConcreteCategory.congr_hom h ((1, 0) : ℤ × ℤ)
  change (1 : ZMod 2) = 0 at hv
  exact (by decide : (1 : ZMod 2) ≠ 0) hv

private lemma transformed_coefficient_distinct : swap ≫ coefficientMap ≠ coefficientMap := by
  intro h
  have hv := ConcreteCategory.congr_hom h ((1, 0) : ℤ × ℤ)
  change (0 : ZMod 2) = 1 at hv
  exact (by decide : (0 : ZMod 2) ≠ 1) hv

private lemma transformed_coefficient_nonzero : swap ≫ coefficientMap ≠ 0 := by
  intro h
  have hv := ConcreteCategory.congr_hom h ((0, 1) : ℤ × ℤ)
  change (1 : ZMod 2) = 0 at hv
  exact (by decide : (1 : ZMod 2) ≠ 0) hv

private def doubling : ℤ →ₗ[ℤ] ℤ := (2 : ℤ) • LinearMap.id

private lemma doubling_injective : Function.Injective doubling := by
  intro x y h
  change 2 * x = 2 * y at h
  exact mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) h

private def unitTensor : ℤ ⊗[ℤ] ZMod 2 := (1 : ℤ) ⊗ₜ[ℤ] (1 : ZMod 2)

private lemma unitTensor_nonzero : unitTensor ≠ 0 := by
  intro h
  have hv := congrArg (TensorProduct.lid ℤ (ZMod 2)) h
  change (TensorProduct.lid ℤ (ZMod 2)) ((1 : ℤ) ⊗ₜ[ℤ] (1 : ZMod 2)) =
    (TensorProduct.lid ℤ (ZMod 2)) 0 at hv
  rw [TensorProduct.lid_tmul, one_smul, map_zero] at hv
  exact (by decide : (1 : ZMod 2) ≠ 0) hv

private lemma doubling_tensor_zero : doubling.rTensor (ZMod 2) unitTensor = 0 := by
  change TensorProduct.map doubling LinearMap.id ((1 : ℤ) ⊗ₜ[ℤ] (1 : ZMod 2)) = 0
  rw [TensorProduct.map_tmul]
  change ((2 : ℤ) • (1 : ℤ)) ⊗ₜ[ℤ] (1 : ZMod 2) = 0
  rw [TensorProduct.smul_tmul']
  have h2 : (2 : ℤ) • (1 : ZMod 2) = 0 := by norm_num
  rw [h2, TensorProduct.tmul_zero]

private lemma coefficient_not_flat : ¬ Module.Flat ℤ (ZMod 2) := by
  intro h
  letI := h
  have hi : Function.Injective (doubling.rTensor (ZMod 2)) :=
    Module.Flat.rTensor_preserves_injective_linearMap doubling doubling_injective
  exact unitTensor_nonzero (hi (doubling_tensor_zero.trans (doubling.rTensor _).map_zero.symm))

private def decode (Q : C) : (G.rightDerived 0).obj Q ⟶ G.obj Q :=
  G.rightDerivedZeroIsoSelf.hom.app Q

private lemma decode_comparison (Q : C) (f : Z ⟶ Q) :
    decode Q (representation.comparison Q 0 (Abelian.Ext.mk₀ f)) = f := by
  rw [representation.comparison_zero_mk₀]
  exact ConcreteCategory.congr_hom (G.rightDerivedZeroIsoSelf_inv_hom_id_app Q) f

private lemma decode_derived (α : G ⟶ G) (Q : C) (f : Z ⟶ Q) :
    decode Q ((NatTrans.rightDerived α 0).app Q
        (representation.comparison Q 0 (Abelian.Ext.mk₀ f))) =
      representation.representingMap representation α ≫ f := by
  have h := representation.comparison_transformation_apply representation α Q 0
    (Abelian.Ext.mk₀ f)
  rw [representation.extTransformation_apply, Abelian.Ext.mk₀_comp_mk₀] at h
  exact (congrArg (decode Q) h).symm.trans (decode_comparison Q _)

private def integerClass : Abelian.Ext.{0} Z Z 0 := Abelian.Ext.mk₀ (𝟙 Z)
private def modularClass : Abelian.Ext.{0} Z N 0 := Abelian.Ext.mk₀ coefficientMap

private lemma modularClass_nonzero : modularClass ≠ 0 := by
  intro h
  apply coefficientMap_nonzero
  apply (Abelian.Ext.mk₀_bijective Z N).injective
  simpa only [Abelian.Ext.mk₀_zero] using h

private lemma derived_integer_value :
    decode Z ((NatTrans.rightDerived η 0).app Z
      (representation.comparison Z 0 integerClass)) = swap := by
  rw [integerClass, decode_derived, η, representation.representingMap_sourceTransformation,
    Category.comp_id]

private lemma derived_composite_value :
    decode Z ((NatTrans.rightDerived (η ≫ θ) 0).app Z
      (representation.comparison Z 0 integerClass)) = shear ≫ swap := by
  rw [integerClass, decode_derived, representation.representingMap_comp,
    η, θ, representation.representingMap_sourceTransformation,
    representation.representingMap_sourceTransformation, Category.comp_id]

private lemma derived_modular_value :
    decode N ((NatTrans.rightDerived η 0).app N
      (representation.comparison N 0 modularClass)) = swap ≫ coefficientMap := by
  rw [modularClass, decode_derived, η, representation.representingMap_sourceTransformation]

example : ¬ Module.Flat ℤ (ZMod 2) ∧ unitTensor ≠ 0 ∧
    doubling.rTensor (ZMod 2) unitTensor = 0 :=
  ⟨coefficient_not_flat, unitTensor_nonzero, doubling_tensor_zero⟩

example : η ≠ 𝟙 G ∧ representation.representingMap representation η = swap :=
  ⟨η_ne_id, representation.representingMap_sourceTransformation representation swap⟩

example : representation.representingMap representation (η ≫ θ) = shear ≫ swap ∧
    shear ≫ swap ≠ swap ≫ shear := by
  constructor
  · rw [representation.representingMap_comp, η, θ,
      representation.representingMap_sourceTransformation,
      representation.representingMap_sourceTransformation]
  · exact orders_distinct

example :
    (decode Z ((NatTrans.rightDerived η 0).app Z
      (representation.comparison Z 0 integerClass))).hom (1, 0) = (0, 1) := by
  rw [derived_integer_value]
  rfl

example :
    (decode Z ((NatTrans.rightDerived (η ≫ θ) 0).app Z
      (representation.comparison Z 0 integerClass))).hom (0, 1) = (1, 1) := by
  rw [derived_composite_value]
  rfl

example : modularClass ≠ 0 ∧ swap ≫ coefficientMap ≠ 0 ∧
    swap ≫ coefficientMap ≠ coefficientMap :=
  ⟨modularClass_nonzero, transformed_coefficient_nonzero, transformed_coefficient_distinct⟩

example : decode N ((NatTrans.rightDerived η 0).app N
    (representation.comparison N 0 modularClass)) = swap ≫ coefficientMap := derived_modular_value

example : representation.comparison N 0
      ((representation.extTransformation representation η 0).app N
        (integerClass.comp (Abelian.Ext.mk₀ coefficientMap) (add_zero 0))) =
    (G.rightDerived 0).map coefficientMap
      ((NatTrans.rightDerived η 0).app Z (representation.comparison Z 0 integerClass)) :=
  representation.comparison_two_sided representation η coefficientMap 0 integerClass

end MathlibExtTest.Ext.RepresentedTransformationInteger
