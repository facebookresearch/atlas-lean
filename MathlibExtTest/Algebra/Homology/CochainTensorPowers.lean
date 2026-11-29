/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.CochainComplex.BinaryTensorPower
import MathlibExt.CategoryTheory.Monoidal.TensorPowers
import MathlibExt.CategoryTheory.DGSource.CochainTensorDifferential
import MathlibExt.CategoryTheory.DGSource.CochainTensorSummands
meta import Mathlib.Tactic.NormNum

/-!
# Canonical powers and an integral odd-degree tensor differential

A two-generator integer complex has generators `a,b` in each degree and the sole nonzero
differential `a ↦ b` in degree zero. The tensor of its odd-degree element with `a` has
second differential `-a ⊗ b`, detected as `-1` by the component projection. Thus the sign
is tested over `ℤ`, where replacing it by `+1` changes the detected value.

The same actual complex instantiates the canonical monoidal power functor and its natural
block splitting, including zero blocks and triple associativity. The weaker binary-power
entry point uses the original tensor coproduct hypotheses and shares the general functor engine.
-/

set_option autoImplicit false
noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped TensorProduct
open CategoryTheory.MonoidalCategory.TensorPower

namespace MathlibExtTest.CochainTensorPowers

private abbrev V : ModuleCat ℤ := ModuleCat.of ℤ (ℤ × ℤ)
private def nilpotent : V ⟶ V := ModuleCat.ofHom
  { toFun := fun z => (0, z.1)
    map_add' := by intro x y; simp
    map_smul' := by intro r x; simp }

private abbrev K : CochainComplex (ModuleCat ℤ) ℤ :=
  CochainComplex.of (fun _ => V) (fun i => if i = 0 then nilpotent else 0) (by
    intro i
    by_cases h : i = 0
    · subst i
      simp
    · simp [h])

private instance (X Y Z : GradedObject ℤ (ModuleCat ℤ)) :
    GradedObject.HasGoodTensor₁₂Tensor X Y Z := by
  intro i j
  infer_instance

private instance (X Y Z : GradedObject ℤ (ModuleCat ℤ)) :
    GradedObject.HasGoodTensorTensor₂₃ X Y Z := by
  intro i j
  infer_instance

private abbrev a : ℤ × ℤ := (1, 0)
private abbrev b : ℤ × ℤ := (0, 1)

private def first : V ⟶ ModuleCat.of ℤ ℤ :=
  ModuleCat.ofHom (LinearMap.fst ℤ ℤ ℤ)
private def second : V ⟶ ModuleCat.of ℤ ℤ :=
  ModuleCat.ofHom (LinearMap.snd ℤ ℤ ℤ)

private def productDetector : V ⊗ V ⟶ ModuleCat.of ℤ ℤ :=
  ModuleCat.ofHom
    ((TensorProduct.lid ℤ ℤ).toLinearMap.comp
      (TensorProduct.map first.hom second.hom))

private def degreeTwoDetector : (K ⊗ K).X 2 ⟶ ModuleCat.of ℤ ℤ :=
  HomologicalComplex.mapBifunctorDesc (K₁ := K) (K₂ := K)
    (F := curriedTensor (ModuleCat ℤ)) (c := ComplexShape.up ℤ)
    (fun p q _ => if p = 1 ∧ q = 1 then productDetector else 0)

private def oddInput : (K ⊗ K).X 1 :=
  (HomologicalComplex.ιTensorObj K K 1 0 1 (by norm_num)) (a ⊗ₜ[ℤ] a)

private lemma K_d_zero_one : K.d 0 1 = nilpotent := by
  change CochainComplex.of.d (fun _ : ℤ => V)
    (fun i => if i = 0 then nilpotent else 0) 0 (0 + 1) = nilpotent
  rw [CochainComplex.of_d]
  rfl

private lemma K_d_one_two : K.d 1 2 = 0 := by
  change CochainComplex.of.d (fun _ : ℤ => V)
    (fun i => if i = 0 then nilpotent else 0) 1 (1 + 1) = 0
  rw [CochainComplex.of_d]
  rfl

private lemma nilpotent_value : nilpotent.hom a = b := rfl

private lemma degreeTwoDetector_ι :
    HomologicalComplex.ιTensorObj K K 1 1 2 (by norm_num) ≫ degreeTwoDetector =
      productDetector := by
  dsimp only [degreeTwoDetector]
  rw [HomologicalComplex.ι_mapBifunctorDesc]
  rfl

private lemma oddDifferential :
    (HomologicalComplex.ιTensorObj K K 1 0 1 (by norm_num)) ≫ (K ⊗ K).d 1 2 =
      -((𝟙 V ⊗ₘ nilpotent) ≫
        HomologicalComplex.ιTensorObj K K 1 1 2 (by norm_num)) := by
  have h := HomologicalComplex.ι_tensorObj_d K K 1 0 1 (by norm_num)
  have h12 : K.d 1 (1 + 1) = 0 := K_d_one_two
  have h01 : K.d 0 (0 + 1) = nilpotent := K_d_zero_one
  erw [h12, h01] at h
  simp only [CategoryTheory.Functor.map_zero, NatTrans.app_zero, zero_comp, zero_add,
    Int.negOnePow_one, Units.smul_def, Units.val_neg, Units.val_one, neg_one_smul] at h
  simpa only [Preadditive.neg_comp, MonoidalCategory.id_tensorHom] using! h

example : K.d 0 1 a = b := by
  rw [K_d_zero_one]
  exact nilpotent_value

example : K.d 0 1 a ≠ 0 := by
  rw [K_d_zero_one]
  intro h
  have hs := congrArg (fun z : ℤ × ℤ => z.2) h
  change (1 : ℤ) = 0 at hs
  exact one_ne_zero hs

example : (CochainComplex.binaryTensorPower (R := ℤ) 0).obj K =
    HomologicalComplex.tensorUnit (ModuleCat ℤ) (ComplexShape.up ℤ) := rfl

example : (CochainComplex.binaryTensorPower (R := ℤ) 2).obj K =
    HomologicalComplex.tensorObj (HomologicalComplex.tensorObj
      (HomologicalComplex.tensorUnit (ModuleCat ℤ) (ComplexShape.up ℤ)) K) K := rfl

example : tensorPowObj K 2 = (𝟙_ (CochainComplex (ModuleCat ℤ) ℤ) ⊗ K) ⊗ K := rfl

example : tensorPowMap (𝟙 K) 3 = 𝟙 (tensorPowObj K 3) := tensorPowMap_id K 3

example : (tensorPowAddIso K 2 0).hom = (ρ_ (tensorPowObj K 2)).inv :=
  tensorPowAddIso_hom_zero_right K 2

example : tensorPowMap (𝟙 K) 3 ≫ (tensorPowAddIso K 1 2).hom =
    (tensorPowAddIso K 1 2).hom ≫ (tensorPowMap (𝟙 K) 1 ⊗ₘ tensorPowMap (𝟙 K) 2) :=
  tensorPowAddIso_hom_naturality (𝟙 K) 1 2

example :
    eqToHom (congrArg (tensorPowObj K) (Nat.add_assoc 1 1 1)) ≫
        (tensorPowAddIso K 1 (1 + 1)).hom ≫
        (tensorPowObj K 1 ◁ (tensorPowAddIso K 1 1).hom) =
      (tensorPowAddIso K (1 + 1) 1).hom ≫
        ((tensorPowAddIso K 1 1).hom ▷ tensorPowObj K 1) ≫ (α_ _ _ _).hom :=
  tensorPowAddIso_hom_assoc K 1 1 1

private lemma pure_product :
    productDetector.hom ((𝟙 V ⊗ₘ nilpotent).hom (a ⊗ₜ[ℤ] a)) = 1 := by
  have hn := ModuleCat.MonoidalCategory.whiskerLeft_apply V nilpotent a a
  change (V ◁ nilpotent).hom (a ⊗ₜ[ℤ] a) = a ⊗ₜ[ℤ] nilpotent.hom a at hn
  erw [nilpotent_value] at hn
  have hw : (𝟙 V ⊗ₘ nilpotent).hom (a ⊗ₜ[ℤ] a) = a ⊗ₜ[ℤ] b := by
    simpa only [MonoidalCategory.id_tensorHom] using! hn
  erw [hw]
  change (TensorProduct.lid ℤ ℤ)
    (TensorProduct.map (LinearMap.fst ℤ ℤ ℤ) (LinearMap.snd ℤ ℤ ℤ)
      ((1, 0) ⊗ₜ[ℤ] (0, 1))) = (1 : ℤ)
  have hm := TensorProduct.map_tmul
    (LinearMap.fst ℤ ℤ ℤ) (LinearMap.snd ℤ ℤ ℤ) (1, 0) (0, 1)
  erw [hm]
  change (TensorProduct.lid ℤ ℤ) ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ)) = 1
  simpa only [smul_eq_mul, one_mul] using
    (TensorProduct.lid_tmul (R := ℤ) (M := ℤ) (1 : ℤ) (1 : ℤ))

example : degreeTwoDetector ((K ⊗ K).d 1 2 oddInput) = -1 := by
  have h : (HomologicalComplex.ιTensorObj K K 1 0 1 (by norm_num) ≫
      (K ⊗ K).d 1 2) ≫ degreeTwoDetector =
        -((𝟙 V ⊗ₘ nilpotent) ≫ productDetector) := by
    erw [oddDifferential]
    simp only [Preadditive.neg_comp, Category.assoc, degreeTwoDetector_ι]
  have hv := congrArg
    (fun f : MonoidalCategory.tensorObj V V ⟶ ModuleCat.of ℤ ℤ => f.hom (a ⊗ₜ[ℤ] a)) h
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_neg,
    LinearMap.neg_apply, pure_product, oddInput] using! hv

example : (-1 : ℤ) ≠ 1 := by norm_num

end MathlibExtTest.CochainTensorPowers
