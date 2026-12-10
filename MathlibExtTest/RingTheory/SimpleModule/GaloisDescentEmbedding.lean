/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.SimpleModule.GaloisDescentEmbedding

open scoped TensorProduct TensorProduct.BaseChange

attribute [local instance] TensorProduct.Algebra.module TensorProduct.Algebra.isScalarTower_left

-- A Galois-stable semisimple module over a finite field contains an extension of scalars.
example {k K A V : Type*} [Field k] [Finite k] [Field K] [Algebra k K] [FiniteDimensional k K]
    [IsGalois k K] [Ring A] [Algebra k A] [AddCommGroup V] [Module k V] [Module K V] [Module A V]
    [IsScalarTower k K V] [IsScalarTower k A V] [SMulCommClass K A V] [FiniteDimensional K V]
    [IsSemisimpleModule (K ⊗[k] A) V] (P : Submodule (K ⊗[k] A) V) (hP : P ≠ ⊥)
    (h : ∀ a : A, (DistribSMul.toLinearMap K P ((1 : K) ⊗ₜ[k] a)).charpoly ∈
      Set.range (Polynomial.map (algebraMap k K))) :
    ∃ (V₁ : Submodule A V) (_ : IsSimpleModule A V₁) (_ : ∀ v ∈ V₁, v ∈ P)
      (φ : K ⊗[k] V₁ →ₗ[K ⊗[k] A] P), Function.Injective φ :=
  IsSemisimpleModule.exists_injective_baseChange_of_charpoly_mem P hP h

-- A multiplicity-free semisimple module embeds when its simple submodules do.
example {R U N : Type*} [Ring R] [AddCommGroup U] [Module R U] [IsSemisimpleModule R U]
    [IsArtinian R U] [AddCommGroup N] [Module R N]
    (hmf : ∀ X Z : Submodule R U, IsAtom X → IsAtom Z → Nonempty (X ≃ₗ[R] Z) → X = Z)
    (hsub : ∀ X : Submodule R U, IsAtom X → ∃ Y : Submodule R N, Nonempty (X ≃ₗ[R] Y)) :
    ∃ φ : U →ₗ[R] N, Function.Injective φ :=
  IsSemisimpleModule.exists_injective_of_forall_isAtom hmf hsub
