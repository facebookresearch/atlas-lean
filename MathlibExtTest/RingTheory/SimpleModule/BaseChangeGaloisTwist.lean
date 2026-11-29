/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.SimpleModule.BaseChangeGaloisTwist

open scoped TensorProduct TensorProduct.BaseChange

-- The Galois twist is a bijection.
example {k K A V : Type*} [Field k] [Field K] [Algebra k K] [Ring A] [Algebra k A]
    [AddCommGroup V] [Module A V] [Module k V] [IsScalarTower k A V] (σ : K ≃ₐ[k] K) :
    Function.Bijective (TensorProduct.BaseChange.galoisSemilinearEquiv (A := A) (V := V) σ) :=
  (TensorProduct.BaseChange.galoisSemilinearEquiv σ).bijective

-- Conjugate modules embed with the same multiplicity.
example {k K A V W W' : Type*} [Field k] [Field K] [Algebra k K] [Ring A] [Algebra k A]
    [AddCommGroup V] [Module A V] [Module k V] [IsScalarTower k A V] (σ : K ≃ₐ[k] K)
    [AddCommGroup W] [Module (K ⊗[k] A) W] [AddCommGroup W'] [Module (K ⊗[k] A) W']
    (ψ : W ≃ₛₗ[(TensorProduct.BaseChange.galoisRingEquiv (A := A) σ).toRingHom] W') (e : ℕ)
    (φ : (Fin e → W) →ₗ[K ⊗[k] A] K ⊗[k] V) (hφ : Function.Injective φ) :
    ∃ φ' : (Fin e → W') →ₗ[K ⊗[k] A] K ⊗[k] V, Function.Injective φ' :=
  TensorProduct.BaseChange.exists_injective_of_semilinearEquiv σ ψ φ hφ
