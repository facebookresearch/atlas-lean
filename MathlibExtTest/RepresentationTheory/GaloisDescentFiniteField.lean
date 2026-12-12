/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.GaloisDescentFiniteField

open scoped TensorProduct TensorProduct.BaseChange

attribute [local instance] TensorProduct.Algebra.module TensorProduct.Algebra.isScalarTower_left

-- A Galois-stable semisimple module over a finite field descends.
example {k K A : Type*} {V : Type} [Field k] [Finite k] [Field K] [Algebra k K]
    [FiniteDimensional k K] [IsGalois k K] [Ring A] [Algebra k A] [AddCommGroup V] [Module k V]
    [Module K V] [Module A V] [IsScalarTower k K V] [IsScalarTower k A V] [SMulCommClass K A V]
    [FiniteDimensional K V] [IsSemisimpleModule (K ⊗[k] A) V]
    (h : ∀ a : A, (DistribSMul.toLinearMap K (⊤ : Submodule (K ⊗[k] A) V)
      ((1 : K) ⊗ₜ[k] a)).charpoly ∈ Set.range (Polynomial.map (algebraMap k K))) :
    ∃ (V₀ : Type) (_ : AddCommGroup V₀) (_ : Module A V₀) (_ : Module k V₀)
      (_ : IsScalarTower k A V₀) (_ : FiniteDimensional k V₀),
      Nonempty (K ⊗[k] V₀ ≃ₗ[K ⊗[k] A] (⊤ : Submodule (K ⊗[k] A) V)) :=
  IsSemisimpleModule.exists_baseChange_linearEquiv_of_charpoly_mem ⊤ h

-- Extension of scalars commutes with products.
noncomputable example {k K A V₁ V₂ : Type*} [Field k] [Field K] [Algebra k K] [Ring A] [Algebra k A]
    [AddCommGroup V₁] [Module A V₁] [Module k V₁] [IsScalarTower k A V₁] [AddCommGroup V₂]
    [Module A V₂] [Module k V₂] [IsScalarTower k A V₂] :
    K ⊗[k] (V₁ × V₂) ≃ₗ[K ⊗[k] A] (K ⊗[k] V₁) × (K ⊗[k] V₂) :=
  TensorProduct.BaseChange.prodEquiv V₁ V₂
