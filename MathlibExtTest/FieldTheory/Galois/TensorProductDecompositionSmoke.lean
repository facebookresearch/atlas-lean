/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.FieldTheory.Galois.TensorProductDecomposition
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Tactic.NormNum

/-!
# Nonreal coordinates of the finite-Galois self-tensor decomposition

For the real-to-complex extension, the two coordinates of (1 + I) ⊗ I are
-1 + I and 1 - I. Swapping which factor is conjugated changes the second
coordinate, so this example checks the orientation of the decomposition.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped TensorProduct ComplexConjugate

namespace TensorProductDecompositionSmoke

/-- The quadratic-extension instance is earned from the stock real dimension of ℂ. -/
private noncomputable instance realComplexQuadratic : Algebra.IsQuadraticExtension ℝ ℂ where
  toFree := inferInstance
  finrank_eq_two' := Complex.finrank_real_complex

example : FiniteDimensional ℝ ℂ := inferInstance

example : IsGalois ℝ ℂ := inferInstance

-- Swapping the tensor factors changes the direct homomorphism's conjugation coordinate.
example :
    Algebra.TensorProduct.finiteGaloisTensorToFunctions ℝ ℂ
        ((Complex.I : ℂ) ⊗ₜ[ℝ] ((1 + Complex.I) : ℂ)) Complex.conjAe =
      1 + Complex.I := by
  rw [Algebra.TensorProduct.finiteGaloisTensorToFunctions_tmul]
  change Complex.I * conj ((1 + Complex.I) : ℂ) = 1 + Complex.I
  apply Complex.ext <;> norm_num [Complex.mul_re, Complex.mul_im]

-- Check both coordinates on the algebra equivalence itself.
example :
    Algebra.TensorProduct.finiteGaloisTensorProductEquiv ℝ ℂ
        (((1 + Complex.I) : ℂ) ⊗ₜ[ℝ] Complex.I) (AlgEquiv.refl : ℂ ≃ₐ[ℝ] ℂ) =
      -1 + Complex.I ∧
    Algebra.TensorProduct.finiteGaloisTensorProductEquiv ℝ ℂ
        (((1 + Complex.I) : ℂ) ⊗ₜ[ℝ] Complex.I) Complex.conjAe =
      1 - Complex.I := by
  constructor
  · rw [Algebra.TensorProduct.finiteGaloisTensorProductEquiv_tmul]
    change ((1 + Complex.I) : ℂ) * Complex.I = -1 + Complex.I
    apply Complex.ext <;> norm_num [Complex.mul_re, Complex.mul_im]
  · rw [Algebra.TensorProduct.finiteGaloisTensorProductEquiv_tmul]
    change ((1 + Complex.I) : ℂ) * conj Complex.I = 1 - Complex.I
    rw [Complex.conj_I]
    apply Complex.ext <;> norm_num [Complex.mul_re, Complex.mul_im]

-- This rejects a decomposition that conjugates the left factor instead.
example :
    Algebra.TensorProduct.finiteGaloisTensorProductEquiv ℝ ℂ
        (((1 + Complex.I) : ℂ) ⊗ₜ[ℝ] Complex.I) Complex.conjAe ≠
      conj ((1 + Complex.I) : ℂ) * Complex.I := by
  rw [Algebra.TensorProduct.finiteGaloisTensorProductEquiv_tmul]
  change ((1 + Complex.I) : ℂ) * conj Complex.I ≠
    conj ((1 + Complex.I) : ℂ) * Complex.I
  intro h
  have him := congrArg Complex.im h
  norm_num [Complex.mul_im] at him

-- The self-extension boundary uses the stock IsGalois.self instance.
example :
    Algebra.TensorProduct.finiteGaloisTensorProductEquiv ℝ ℝ
        ((3 : ℝ) ⊗ₜ[ℝ] (-2 : ℝ)) (AlgEquiv.refl : ℝ ≃ₐ[ℝ] ℝ) = -6 := by
  rw [Algebra.TensorProduct.finiteGaloisTensorProductEquiv_tmul]
  norm_num

end TensorProductDecompositionSmoke
