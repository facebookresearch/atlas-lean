/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.AugmentedWeilAlgebra.TensorProduct
import all MathlibExtTest.RingTheory.AugmentedWeilAlgebra.TensorProduct
meta import Mathlib.Tactic.NormNum

/-! The tensor coproduct of a square-zero algebra and the tensor of two square-zero algebras
has a nonzero third augmentation power and zero fourth augmentation power. -/

open CategoryTheory AugmentedWeilAlgebra
open scoped TensorProduct

namespace AugmentedWeilAlgebraTensorAdjacentPowersTest

open MathlibExtTest.RingTheory.AugmentedWeilAlgebra.TensorProduct
  (QW QT epsilon leftDirection rightDirection tangentCoefficient detectMixed detectMixed_epsilon)

private abbrev cube := tensorProduct ℚ QW QT
private abbrev K := RingHom.ker cube.augmentation
private def inner : QW.carrier ⊗[ℚ] QW.carrier :=
  (epsilon ⊗ₜ[ℚ] (1 : QW.carrier)) + ((1 : QW.carrier) ⊗ₜ[ℚ] epsilon)
private def x : QW.carrier ⊗[ℚ] QT.carrier :=
  (forgetToCommAlgCat.map (tensorProductIncludeLeft ℚ QW QT)).hom epsilon
private def y : QW.carrier ⊗[ℚ] QT.carrier :=
  (forgetToCommAlgCat.map (tensorProductIncludeRight ℚ QW QT)).hom inner

private theorem epsilon_mul_self : epsilon * epsilon = 0 := by
  apply ULift.ext
  change (TrivSqZeroExt.inr (fun _ : Fin 1 ↦ (1 : ℚ)) :
    TrivSqZeroExt ℚ (Fin 1 → ℚ)) * TrivSqZeroExt.inr (fun _ ↦ 1) = 0
  rw [TrivSqZeroExt.inr_mul_inr]

private theorem inner_sq : inner ^ 2 = (epsilon ⊗ₜ[ℚ] epsilon) + (epsilon ⊗ₜ[ℚ] epsilon) := by
  change ((epsilon ⊗ₜ[ℚ] (1 : QW.carrier)) + ((1 : QW.carrier) ⊗ₜ[ℚ] epsilon)) ^ 2 = _
  simp only [pow_two, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
    epsilon_mul_self, _root_.TensorProduct.zero_tmul, _root_.TensorProduct.tmul_zero, zero_add,
    add_zero]

private theorem inner_sq_coefficient : detectMixed (inner ^ 2) = 2 := by
  rw [inner_sq, map_add, detectMixed_epsilon]
  norm_num

private theorem aug_inner : QT.augmentation inner = 0 := by
  have hl : QT.augmentation leftDirection = 0 :=
    DFunLike.congr_fun (augmentation_comm (tensorProductIncludeLeft ℚ QW QW)) epsilon
  have hr : QT.augmentation rightDirection = 0 :=
    DFunLike.congr_fun (augmentation_comm (tensorProductIncludeRight ℚ QW QW)) epsilon
  change QT.augmentation (leftDirection + rightDirection) = 0
  rw [map_add, hl, hr, add_zero]

example : QW.order = 1 ∧ QT.order = 2 := ⟨rfl, rfl⟩
example : RingHom.ker QW.augmentation ^ 2 = ⊥ := QW.augmentationKernel_pow_succ
example : RingHom.ker QT.augmentation ^ 2 ≠ ⊥ := by
  intro h
  have hm := Ideal.pow_mem_pow (RingHom.mem_ker.mpr aug_inner) 2
  rw [h] at hm
  have hz : inner ^ 2 = 0 := hm
  have hc := congrArg detectMixed hz
  exact (by norm_num : (2 : ℚ) ≠ 0)
    (inner_sq_coefficient.symm.trans (hc.trans (map_zero detectMixed)))

private def innerCoefficient : QT.carrier →ₗ[ℚ] ℚ := detectMixed

private def topCoefficient : (QW.carrier ⊗[ℚ] QT.carrier) →ₗ[ℚ] ℚ :=
  (_root_.TensorProduct.lid ℚ ℚ).toLinearMap.comp
    (_root_.TensorProduct.map tangentCoefficient innerCoefficient)

private def innerSquare : QT.carrier := inner ^ 2

private theorem mixed_word : x * y ^ 2 = epsilon ⊗ₜ[ℚ] innerSquare := by
  have hy : y ^ 2 = (1 : QW.carrier) ⊗ₜ[ℚ] innerSquare :=
    (map_pow (Algebra.TensorProduct.includeRight :
      QT.carrier →ₐ[ℚ] (QW.carrier ⊗[ℚ] QT.carrier)) (inner : QT.carrier) 2).symm
  rw [hy]
  change (epsilon ⊗ₜ[ℚ] (1 : QT.carrier)) * ((1 : QW.carrier) ⊗ₜ[ℚ] innerSquare) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

private theorem mixed_coefficient : topCoefficient (x * y ^ 2) = 2 := by
  have h : innerCoefficient innerSquare = 2 := inner_sq_coefficient
  rw [mixed_word]
  simp only [topCoefficient, LinearMap.comp_apply, _root_.TensorProduct.map_tmul, h]
  change (1 : ℚ) * 2 = 2
  norm_num

private theorem mixed_mem : x * y ^ 2 ∈ K ^ 3 := by
  have hx : x ∈ K := RingHom.mem_ker.mpr
    (DFunLike.congr_fun (augmentation_comm (tensorProductIncludeLeft ℚ QW QT)) epsilon)
  have hy : y ∈ K := RingHom.mem_ker.mpr
    ((DFunLike.congr_fun (augmentation_comm (tensorProductIncludeRight ℚ QW QT)) inner).trans
      aug_inner)
  rw [show (3 : ℕ) = 1 + 2 from rfl, pow_add, pow_one]
  exact Ideal.mul_mem_mul hx (Ideal.pow_mem_pow hy 2)

example : K ^ 3 ≠ ⊥ := by
  intro h
  have hm := mixed_mem
  rw [h] at hm
  have hz : x * y ^ 2 = 0 := hm
  have hc := congrArg topCoefficient hz
  rw [mixed_coefficient, map_zero] at hc
  norm_num at hc

example : K ^ 4 = ⊥ := cube.augmentationKernel_pow_succ

-- The two outer left inclusions multiply to the inclusion of ε², which is zero.
example : x * y ^ 2 * x = 0 := by
  calc
    x * y ^ 2 * x = (x * x) * y ^ 2 := mul_right_comm x (y ^ 2) x
    _ = 0 := by
      change ((epsilon ⊗ₜ[ℚ] (1 : QT.carrier)) * (epsilon ⊗ₜ[ℚ] (1 : QT.carrier))) * y ^ 2 = 0
      rw [Algebra.TensorProduct.tmul_mul_tmul, epsilon_mul_self, _root_.TensorProduct.zero_tmul,
        zero_mul]

end AugmentedWeilAlgebraTensorAdjacentPowersTest
