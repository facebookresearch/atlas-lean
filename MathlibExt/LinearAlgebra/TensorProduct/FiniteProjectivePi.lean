/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.TensorProduct.FiniteProjectiveCoefficients
public import MathlibExt.LinearAlgebra.TensorProduct.PiFiniteFactor
import Mathlib.Tactic

/-!
# Tensor coefficients and arbitrary products

The canonical product comparison is TensorProduct.piRightHom. A finite
dual basis constructs its inverse by a finite sum of coefficient vectors.
Finite projectivity therefore earns the arbitrary-product comparison;
the product index itself need not be finite.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped TensorProduct

universe u v w z

namespace TensorProduct.FiniteProjective

variable {R : Type u} [CommRing R]
  {M : Type v} [AddCommGroup M] [Module R M]
  (b : Module.FiniteDualBasis (R := R) (M := M))
  {ι : Type w} (X : ι → Type z) [∀ i, AddCommGroup (X i)] [∀ i, Module R (X i)]

/-- The actual finite-dual-basis coefficient of a tensor. -/
def read (j : Fin b.width) (i : ι) : M ⊗[R] X i →ₗ[R] X i :=
  (TensorProduct.lid R (X i)).toLinearMap.comp
    (TensorProduct.map (b.coefficient j) LinearMap.id)

@[simp]
theorem read_tmul (j : Fin b.width) (i : ι) (m : M) (x : X i) :
    read b X j i (m ⊗ₜ[R] x) = b.coefficient j m • x := by
  simp [read, TensorProduct.map_tmul, TensorProduct.lid_tmul]

/-- Finite reconstruction acts on every actual tensor, not only its generators. -/
theorem reconstruct_tensor (i : ι) (t : M ⊗[R] X i) :
    ∑ j, b.vector j ⊗ₜ[R] read b X j i t = t := by
  induction t using TensorProduct.inductionOn with
  | zero => simp
  | tmul m x =>
      simp only [read_tmul]
      exact (b.tmul_decomposition m x).symm
  | add x y hx hy =>
      simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, hx, hy]

/-- The inverse product map is the actual finite dual-basis sum. -/
def inverse : (∀ i, M ⊗[R] X i) →ₗ[R] M ⊗[R] (∀ i, X i) :=
  ∑ j, (TensorProduct.mk R M (∀ i, X i) (b.vector j)).comp
    (LinearMap.pi (fun i => (read b X j i).comp (LinearMap.proj i)))

@[simp]
theorem inverse_apply (x : ∀ i, M ⊗[R] X i) :
    inverse b X x = ∑ j, b.vector j ⊗ₜ[R] (fun i => read b X j i (x i)) := by
  simp [inverse]

/-- The canonical comparison followed by the finite inverse is identity. -/
theorem comparison_inverse :
    (TensorProduct.piRightHom R R M X).comp (inverse b X) = LinearMap.id := by
  ext x i
  simp only [LinearMap.comp_apply, inverse_apply, map_sum,
    TensorProduct.piRightHom_tmul, Finset.sum_apply, LinearMap.id_apply]
  exact reconstruct_tensor b X i (x i)

/-- The finite inverse followed by the canonical comparison is identity. -/
theorem inverse_comparison :
    (inverse b X).comp (TensorProduct.piRightHom R R M X) = LinearMap.id := by
  apply TensorProduct.ext'
  intro m x
  simp only [LinearMap.comp_apply, TensorProduct.piRightHom_tmul, inverse_apply,
    read_tmul, LinearMap.id_apply]
  exact (b.tmul_decomposition m x).symm

/-- The canonical finite-projective inverse has the actual finite coefficient formula.
The product equivalence itself is the existing finite-factor comparison. -/
theorem canonical_inverse_formula [Module.Finite R M] [Module.Projective R M] :
    (TensorProduct.piRightFiniteFactor R X M).symm.toLinearMap = inverse b X := by
  ext x
  apply (TensorProduct.piRightFiniteFactor R X M).injective
  have h := LinearMap.congr_fun (comparison_inverse b X) x
  change TensorProduct.piRightFiniteFactor R X M
      ((TensorProduct.piRightFiniteFactor R X M).symm x) =
    TensorProduct.piRightFiniteFactor R X M (inverse b X x)
  rw [LinearEquiv.apply_symm_apply]
  exact h.symm

end TensorProduct.FiniteProjective
