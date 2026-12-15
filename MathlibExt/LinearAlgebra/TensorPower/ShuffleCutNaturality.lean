/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.TensorPower.ShuffleCutDescents

/-!
# Naturality of integral shuffle cuts

Fixed-cut signed shuffles and their both-positive convolution commute with uniform
linear maps on the tensor factors. Tensoring with an independent coefficient map
preserves this square. The statements hold over every commutative ring and use
the existing signed permutation expansion of the cut operators.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped TensorProduct BigOperators

universe u v v' w w'

namespace TensorPower

variable {k : Type u} [CommRing k]
  {V : Type v} [AddCommGroup V] [Module k V]
  {W : Type v'} [AddCommGroup W] [Module k W]
  {M : Type w} [AddCommGroup M] [Module k M]
  {N : Type w'} [AddCommGroup N] [Module k N]

/-- A fixed signed shuffle cut commutes with a uniform linear map on the tensor factors.
The proof uses the existing signed permutation expansion of the cut operator. -/
theorem shuffleCutEnd_naturality {n : ℕ} (c : ShuffleDegreeCut n) (g : V →ₗ[k] W) :
    (PiTensorProduct.map (fun _ : Fin n => g)).comp (shuffleCutEnd (V := V) c) =
      (shuffleCutEnd (V := W) c).comp (PiTensorProduct.map (fun _ : Fin n => g)) := by
  classical
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro a
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
    shuffleCutEnd_eq_sum_cast, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearEquiv.coe_toLinearMap, PiTensorProduct.reindex_tprod,
    PiTensorProduct.map_tprod, map_sum, map_zsmul]

/-- Summing only both-positive cuts preserves naturality over every commutative ring. -/
theorem properShuffleConvolutionTwo_naturality (n : ℕ) (g : V →ₗ[k] W) :
    (PiTensorProduct.map (fun _ : Fin n => g)).comp
        (properShuffleConvolutionTwo (V := V) n) =
      (properShuffleConvolutionTwo (V := W) n).comp
        (PiTensorProduct.map (fun _ : Fin n => g)) := by
  classical
  apply LinearMap.ext
  intro x
  simp only [properShuffleConvolutionTwo, LinearMap.comp_apply,
    LinearMap.sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro c _
  exact DFunLike.congr_fun (shuffleCutEnd_naturality c.val g) x

/-- Proper convolution is simultaneously natural in the coefficient and the uniform
tensor tail. All four module carrier universes are independent. -/
theorem coefficientProperShuffleConvolutionTwo_naturality (n : ℕ)
    (g : V →ₗ[k] W) (f : M →ₗ[k] N) :
    (TensorProduct.map f (PiTensorProduct.map (fun _ : Fin n => g))).comp
        (TensorProduct.map LinearMap.id (properShuffleConvolutionTwo (V := V) n)) =
      (TensorProduct.map LinearMap.id (properShuffleConvolutionTwo (V := W) n)).comp
        (TensorProduct.map f (PiTensorProduct.map (fun _ : Fin n => g))) := by
  rw [← TensorProduct.map_comp, ← TensorProduct.map_comp]
  simp only [LinearMap.comp_id, LinearMap.id_comp]
  rw [properShuffleConvolutionTwo_naturality]

end TensorPower
