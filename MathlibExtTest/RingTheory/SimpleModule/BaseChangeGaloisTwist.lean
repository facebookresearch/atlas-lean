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

-- The Galois twist sends `c ⊗ v` to `σ c ⊗ v`.
example {k K A V : Type*} [Field k] [Field K] [Algebra k K] [Ring A] [Algebra k A]
    [AddCommGroup V] [Module A V] [Module k V] [IsScalarTower k A V] (σ : K ≃ₐ[k] K) (c : K)
    (v : V) :
    TensorProduct.BaseChange.galoisSemilinearEquiv (A := A) σ (c ⊗ₜ[k] v) = σ c ⊗ₜ[k] v :=
  rfl

-- The Galois twist is semilinear over `σ ⊗ id`.
example {k K A V : Type*} [Field k] [Field K] [Algebra k K] [Ring A] [Algebra k A]
    [AddCommGroup V] [Module A V] [Module k V] [IsScalarTower k A V] (σ : K ≃ₐ[k] K)
    (u : K ⊗[k] A) (x : K ⊗[k] V) :
    TensorProduct.BaseChange.galoisSemilinearEquiv (A := A) σ (u • x) =
      TensorProduct.BaseChange.galoisRingEquiv (A := A) σ u •
        TensorProduct.BaseChange.galoisSemilinearEquiv (A := A) σ x :=
  (TensorProduct.BaseChange.galoisSemilinearEquiv (A := A) σ).map_smulₛₗ u x

-- On pure tensors, the scalar `c ⊗ a` is twisted to `σ c ⊗ a`.
example {k K A V : Type*} [Field k] [Field K] [Algebra k K] [Ring A] [Algebra k A]
    [AddCommGroup V] [Module A V] [Module k V] [IsScalarTower k A V] (σ : K ≃ₐ[k] K)
    (c c' : K) (a : A) (v : V) :
    TensorProduct.BaseChange.galoisSemilinearEquiv (A := A) σ
        ((c ⊗ₜ[k] a) • (c' ⊗ₜ[k] v)) = (σ c ⊗ₜ[k] a) • (σ c' ⊗ₜ[k] v) := by
  rw [LinearEquiv.map_smulₛₗ, TensorProduct.BaseChange.galoisSemilinearEquiv_tmul]
  rfl

-- Conjugate modules embed with the same multiplicity.
example {k K A V W W' : Type*} [Field k] [Field K] [Algebra k K] [Ring A] [Algebra k A]
    [AddCommGroup V] [Module A V] [Module k V] [IsScalarTower k A V] (σ : K ≃ₐ[k] K)
    [AddCommGroup W] [Module (K ⊗[k] A) W] [AddCommGroup W'] [Module (K ⊗[k] A) W']
    (ψ : W ≃ₛₗ[(TensorProduct.BaseChange.galoisRingEquiv (A := A) σ).toRingHom] W') (e : ℕ)
    (φ : (Fin e → W) →ₗ[K ⊗[k] A] K ⊗[k] V) (hφ : Function.Injective φ) :
    ∃ φ' : (Fin e → W') →ₗ[K ⊗[k] A] K ⊗[k] V, Function.Injective φ' :=
  TensorProduct.BaseChange.exists_injective_of_semilinearEquiv σ ψ φ hφ
