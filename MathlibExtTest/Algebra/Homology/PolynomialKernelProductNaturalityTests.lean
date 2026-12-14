/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.SingleRawMultiplication
import MathlibExtTest.Algebra.Homology.PolynomialSquareZeroKernelCoefficientTests
import Mathlib.Algebra.Algebra.Bilinear
private import Mathlib.Tactic

/-!
# The original polynomial kernel lifts and their actual products

The same polynomial and square-zero coefficient complexes use their actual
ring multiplications. The raw kernel product multiplies two original lifted
classes before the native coefficient map. Its tensor input is the original
degree-zero summand containing one tensor one, and its reader is the original
single-complex coordinate. No monoid structure on either kernel is used.

The original product of X and X+X² reads X²+X³ and is nonzero. The actual
coefficient map sends the product of those lifts to the product of the two
evaluated lifts. Its reader is zero because the coefficient is square-zero.
-/

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory HomologicalComplex CochainComplex
open CochainComplex.HomComplex
open CochainComplex.HomComplex.Cochain
open MathlibExtTest.PolynomialSquareZeroKernelCoefficients
open scoped TensorProduct

namespace MathlibExtTest.PolynomialKernelProducts

local instance gradedTensor : ∀ (X Y : GradedObject ℤ M), GradedObject.HasTensor X Y := by
  intro X Y
  dsimp only [GradedObject.HasTensor, GradedObject.HasMap]
  intro i
  infer_instance
local instance tensorLeftEmpty : ∀ (X : M), PreservesColimit (Functor.empty.{0} M)
    ((curriedTensor M).obj X) := by intros; infer_instance
local instance tensorRightEmpty : ∀ (X : M), PreservesColimit (Functor.empty.{0} M)
    ((curriedTensor M).flip.obj X) := by intros; infer_instance
local instance tensor12 : ∀ (X Y Z : GradedObject ℤ M),
    GradedObject.HasGoodTensor₁₂Tensor X Y Z := by intros; infer_instance
local instance tensor23 : ∀ (X Y Z : GradedObject ℤ M),
    GradedObject.HasGoodTensorTensor₂₃ X Y Z := by intros; infer_instance
local instance tensor4 : ∀ (W X Y Z : GradedObject ℤ M),
    GradedObject.HasTensor₄ObjExt W X Y Z := by intros; infer_instance
local instance cochainMonoidalPreadditive : MonoidalPreadditive (CochainComplex M ℤ) :=
  CochainComplex.moduleCochainMonoidalPreadditive (R := ℤ)

private abbrev μP : P ⊗ P ⟶ P := ModuleCat.ofHom (LinearMap.mul' ℤ (Polynomial ℤ))
private abbrev μS : T ⊗ T ⟶ T := ModuleCat.ofHom (LinearMap.mul' ℤ S)
private abbrev μZ : Z ⊗ Z ⟶ Z := ModuleCat.ofHom (LinearMap.mul' ℤ ℤ)
private abbrev μA : A ⊗ A ⟶ A := CochainComplex.singleRawMul μP
private abbrev μB : B ⊗ B ⟶ B := CochainComplex.singleRawMul μS
private abbrev μU : U ⊗ U ⟶ U := CochainComplex.singleRawMul μZ

private theorem moduleMul_map {V W : Type} [CommRing V] [CommRing W]
    [Algebra ℤ V] [Algebra ℤ W] (f : V →ₐ[ℤ] W) :
    ModuleCat.ofHom (LinearMap.mul' ℤ V) ≫ ModuleCat.ofHom f.toLinearMap =
      (ModuleCat.ofHom f.toLinearMap ⊗ₘ ModuleCat.ofHom f.toLinearMap) ≫
        ModuleCat.ofHom (LinearMap.mul' ℤ W) := by
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro x y
  simpa [ModuleCat.comp_apply, ModuleCat.tensorHom_tmul] using f.map_mul x y

private theorem μA_aug : μA ≫ εP = (εP ⊗ₘ εP) ≫ μU := by
  simpa only [μA, μU, εP] using CochainComplex.singleRawMul_map μP μZ
    (ModuleCat.ofHom polynomialAugmentation.toLinearMap) (moduleMul_map polynomialAugmentation)
private theorem μB_aug : μB ≫ εS = (εS ⊗ₘ εS) ≫ μU := by
  simpa only [μB, μU, εS] using CochainComplex.singleRawMul_map μS μZ
    (ModuleCat.ofHom targetAugmentation.toLinearMap) (moduleMul_map targetAugmentation)
private theorem μA_coefficient : μA ≫ α = (α ⊗ₘ α) ≫ μB := by
  simpa only [μA, μB, α] using CochainComplex.singleRawMul_map μP μS
    (ModuleCat.ofHom coefficient.toLinearMap) (moduleMul_map coefficient)

private def sourceProduct (p q : Polynomial ℤ)
    (hp : polynomialAugmentation p = 0) (hq : polynomialAugmentation q = 0) :
    Cochain (U ⊗ U) (kernel εP) 0 :=
  (tensor (originalClass p hp) (originalClass q hq)).comp
    (ofHom (CategoryTheory.MonoidalCategory.kernelMulOf μA μU εP μA_aug)) (add_zero 0)
private def targetProduct (b c : S)
    (hb : targetAugmentation b = 0) (hc : targetAugmentation c = 0) :
    Cochain (U ⊗ U) (kernel εS) 0 :=
  (tensor (evaluatedClass b hb) (evaluatedClass c hc)).comp
    (ofHom (CategoryTheory.MonoidalCategory.kernelMulOf μB μU εS μB_aug)) (add_zero 0)

private def tensorValue {V : M} (z : Cochain (U ⊗ U) (single.obj V) 0) : V :=
  (singleObjXSelf (.up ℤ) 0 V).hom.hom
    ((z.v 0 0 rfl).hom ((ιTensorObj U U 0 0 0 rfl).hom
      (((singleObjXSelf (.up ℤ) 0 Z).inv.hom 1) ⊗ₜ[ℤ]
        ((singleObjXSelf (.up ℤ) 0 Z).inv.hom 1))))
private def sourceReader (z : Cochain (U ⊗ U) (kernel εP) 0) : Polynomial ℤ :=
  tensorValue (z.comp (ofHom (kernel.ι εP)) (add_zero 0))
private def targetReader (z : Cochain (U ⊗ U) (kernel εS) 0) : S :=
  tensorValue (z.comp (ofHom (kernel.ι εS)) (add_zero 0))

private theorem tensorValue_zero {V : M} :
    tensorValue (0 : Cochain (U ⊗ U) (single.obj V) 0) = 0 := by
  simp only [tensorValue, Cochain.zero_v, ModuleCat.hom_zero, LinearMap.zero_apply, map_zero]
private theorem sourceReader_zero : sourceReader 0 = 0 := by
  simp only [sourceReader, Cochain.zero_comp, tensorValue_zero]

private theorem point_one {V : M} (x : V) : (point V x).hom 1 = x := by
  change (1 : ℤ) • x = x
  exact one_smul ℤ x

private theorem tensorValue_mul {V : M} (μ : V ⊗ V ⟶ V) (x y : V) :
    tensorValue ((tensor (ofHom (single.map (point V x)))
        (ofHom (single.map (point V y)))).comp
      (ofHom (CochainComplex.singleRawMul μ)) (add_zero 0)) = μ.hom (x ⊗ₜ[ℤ] y) := by
  let eZ := singleObjXSelf (.up ℤ) 0 Z
  let eV := singleObjXSelf (.up ℤ) 0 V
  have h : ιTensorObj U U 0 0 0 rfl ≫
      (((single.map (point V x)) ⊗ₘ (single.map (point V y))) ≫
        CochainComplex.singleRawMul μ).f 0 =
      (eZ.hom ⊗ₘ eZ.hom) ≫ (point V x ⊗ₘ point V y) ≫ μ ≫ eV.inv := by
    simpa only [eZ, eV, single_map_f_self, Category.assoc,
      tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, Category.comp_id] using
      CochainComplex.singleRawMul_tensorMap_ι μ (point V x) (point V y)
  have h' := ((eZ.inv ⊗ₘ eZ.inv) ≫= h) =≫ eV.hom
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id,
    Iso.inv_hom_id_assoc, id_tensorHom, whiskerLeft_id, Category.id_comp,
    Category.comp_id] at h'
  have hv := ConcreteCategory.congr_hom h' ((1 : ℤ) ⊗ₜ[ℤ] (1 : ℤ))
  simpa only [tensorValue, Cochain.tensor_ofHom, ← ofHom_comp, ofHom_v,
    ModuleCat.comp_apply, ModuleCat.tensorHom_tmul, point_one, eZ, eV] using hv

private theorem sourceProduct_read (p q : Polynomial ℤ)
    (hp : polynomialAugmentation p = 0) (hq : polynomialAugmentation q = 0) :
    sourceReader (sourceProduct p q hp hq) = p * q := by
  unfold sourceReader sourceProduct originalClass
  rw [tensor_liftKernel_mulOf_comp_ι]
  simpa only [μA, μP, polynomialPoint, ModuleCat.ofHom_apply, LinearMap.mul'_apply] using
    tensorValue_mul μP p q
private theorem targetProduct_read (b c : S)
    (hb : targetAugmentation b = 0) (hc : targetAugmentation c = 0) :
    targetReader (targetProduct b c hb hc) = b * c := by
  unfold targetReader targetProduct evaluatedClass
  rw [tensor_liftKernel_mulOf_comp_ι]
  simpa only [μB, μS, targetPoint, ModuleCat.ofHom_apply, LinearMap.mul'_apply] using
    tensorValue_mul μS b c

private theorem targetAugmentation_coefficient (p : Polynomial ℤ)
    (hp : polynomialAugmentation p = 0) : targetAugmentation (coefficient p) = 0 := by
  have h := congrArg (fun f : Polynomial ℤ →ₐ[ℤ] ℤ => f p) augmentation_compatibility
  exact h.trans hp

private theorem sourceProduct_map (p q : Polynomial ℤ)
    (hp : polynomialAugmentation p = 0) (hq : polynomialAugmentation q = 0) :
    (sourceProduct p q hp hq).comp (ofHom κ) (add_zero 0) =
      targetProduct (coefficient p) (coefficient q)
        (targetAugmentation_coefficient p hp) (targetAugmentation_coefficient q hq) := by
  simpa only [sourceProduct, targetProduct, originalClass, evaluatedClass, κ,
    ← ofHom_comp, polynomialPoint_comp_coefficient] using
    tensor_liftKernel_mulOf_comp_kernelMap μA μU μB μU εP εS μA_aug μB_aug
      α (𝟙 U) chain_augmentation_square μA_coefficient
      (ofHom (polynomialPoint p)) (ofHom (polynomialPoint q))
      (by rw [← ofHom_comp, polynomialPoint_annihilated p hp, ofHom_zero])
      (by rw [← ofHom_comp, polynomialPoint_annihilated q hq, ofHom_zero])

private abbrev x := (Polynomial.X : Polynomial ℤ)
private abbrev q := x + x ^ 2
private theorem hx : polynomialAugmentation x = 0 := by simp [x, polynomialAugmentation]
private theorem hq : polynomialAugmentation q = 0 := by simp [q, x, polynomialAugmentation]

example : sourceReader (sourceProduct x q hx hq) = x ^ 2 + x ^ 3 := by
  rw [sourceProduct_read]
  ring

example : sourceProduct x q hx hq ≠ 0 := by
  intro h
  have hr := sourceProduct_read x q hx hq
  rw [h, sourceReader_zero] at hr
  have hpq : x * q = x ^ 2 + x ^ 3 := by dsimp only [q]; ring
  rw [hpq] at hr
  have hc := congrArg (fun p : Polynomial ℤ => p.coeff 2) hr
  norm_num [x] at hc

example : (sourceProduct x q hx hq).comp (ofHom κ) (add_zero 0) =
    targetProduct (coefficient x) (coefficient q)
      (targetAugmentation_coefficient x hx) (targetAugmentation_coefficient q hq) :=
  sourceProduct_map x q hx hq

example : targetReader ((sourceProduct x q hx hq).comp (ofHom κ) (add_zero 0)) = 0 := by
  rw [sourceProduct_map, targetProduct_read]
  simp only [x, q, coefficient_X, coefficient_X_add_square, ← pow_two, nilpotent_square]

example : targetReader ((sourceProduct x q hx hq).comp (ofHom κ) (add_zero 0)) ≠
    (2 : ℤ) • nilpotent := by
  intro h
  have hr : targetReader ((sourceProduct x q hx hq).comp (ofHom κ) (add_zero 0)) = 0 := by
    rw [sourceProduct_map, targetProduct_read]
    simp only [x, q, coefficient_X, coefficient_X_add_square, ← pow_two, nilpotent_square]
  have hc := congrArg TrivSqZeroExt.snd (hr.symm.trans h)
  norm_num [nilpotent, TrivSqZeroExt.inr] at hc

end MathlibExtTest.PolynomialKernelProducts
