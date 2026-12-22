/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.RingTheory.AugmentedWeilAlgebra.FiniteLimits
import all MathlibExt.RingTheory.AugmentedWeilAlgebra.TensorProduct
import all MathlibExt.RingTheory.AugmentedWeilAlgebra.Basic
import all MathlibExt.RingTheory.AugmentedWeilAlgebra.SquareZero
meta import Mathlib.Tactic.NormNum

/-! The pullback over the scalar field keeps independent coordinates in factors of orders
one and two. The limit lift can use the multiplication map out of the tensor factor on
one leg and keep the tensor itself on the other. -/

open CategoryTheory Limits
open scoped TensorProduct

namespace AugmentedWeilAlgebra.UnequalOrderPullbackTests

private abbrev A := finiteSquareZero.{0} ℚ 1
private abbrev B := tensorProduct ℚ A A
private abbrev F := forgetToCommAlgCat.{0, 0} (𝕜 := ℚ)
private abbrev f := toScalarCoefficient ℚ A
private abbrev g := toScalarCoefficient ℚ B
private abbrev P := pullbackWeil f g

private def entry (a b : ℚ) : A.carrier := ULift.up ⟨a, fun _ ↦ b⟩

example : A.order = 1 ∧ B.order = 2 ∧ P.order = 2 := ⟨rfl, rfl, rfl⟩

private def sample : P.carrier := ⟨(entry 0 9, entry 0 11 ⊗ₜ[ℚ] entry 1 2), by
  apply ULift.ext
  change (0 : ℚ) = B.augmentation (entry 0 11 ⊗ₜ[ℚ] entry 1 2)
  rw [tensorProduct_augmentation_tmul]
  exact (zero_mul (A.augmentation (entry 1 2))).symm⟩

example : sample ∈ RingHom.ker P.augmentation := RingHom.mem_ker.mpr rfl

private def tangent : A.carrier →ₗ[ℚ] ℚ :=
  let d : A.carrier →ₗ[ℚ] TrivSqZeroExt ℚ (Fin 1 → ℚ) := ULift.moduleEquiv.toLinearMap
  (LinearMap.proj 0).comp ((TrivSqZeroExt.sndHom ℚ (Fin 1 → ℚ)).comp d)

private def mixed : (A.carrier ⊗[ℚ] A.carrier) →ₗ[ℚ] ℚ :=
  (TensorProduct.lid ℚ ℚ).toLinearMap.comp (TensorProduct.map tangent tangent)

private theorem mixed_tmul (a b c d : ℚ) : mixed (entry a b ⊗ₜ[ℚ] entry c d) = b * d := by
  simp only [mixed, LinearMap.comp_apply, TensorProduct.map_tmul]
  rfl

example : ((F.map (pullbackFst f g)).hom sample).down.snd 0 = 9 := rfl

example : mixed ((F.map (pullbackSnd f g)).hom sample) = 22 := by
  change mixed (entry 0 11 ⊗ₜ[ℚ] entry 1 2) = 22
  rw [mixed_tmul]
  norm_num

private def multiplyLeg : B ⟶ A := tensorProductDesc (𝟙 A) (𝟙 A)

private def client : PullbackCone f g := PullbackCone.mk multiplyLeg (𝟙 B)
  ((scalarCoefficientIsTerminal ℚ).hom_ext _ _)

private abbrev lift := (pullbackConeIsLimit f g).lift client
private abbrev input : B.carrier := entry 2 3 ⊗ₜ[ℚ] entry 5 7

example : ((F.map (lift ≫ pullbackFst f g)).hom input).down.snd 0 = 29 := by
  change ((F.map multiplyLeg).hom input).down.snd 0 = 29
  rw [show multiplyLeg = tensorProductDesc (𝟙 A) (𝟙 A) from rfl, tensorProductDesc_tmul]
  change ((2 : ℚ) * 7 + 3 * 5) = 29
  norm_num

example : mixed ((F.map (lift ≫ pullbackSnd f g)).hom input) = 21 := by
  change mixed (entry 2 3 ⊗ₜ[ℚ] entry 5 7) = 21
  rw [mixed_tmul]
  norm_num

end AugmentedWeilAlgebra.UnequalOrderPullbackTests
