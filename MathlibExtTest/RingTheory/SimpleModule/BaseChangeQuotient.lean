/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.SimpleModule.BaseChangeQuotient

open scoped TensorProduct TensorProduct.BaseChange

attribute [local instance] TensorProduct.Algebra.module

-- A simple module over `K ⊗[k] A` is a quotient of the base change of a simple `A`-module.
example {k K A W : Type*} [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [Ring A]
    [Algebra k A] [AddCommGroup W] [Module k W] [Module K W] [Module A W] [IsScalarTower k K W]
    [IsScalarTower k A W] [SMulCommClass K A W] [FiniteDimensional K W]
    [IsSimpleModule (K ⊗[k] A) W] :
    ∃ (V : Submodule A W) (f : K ⊗[k] V →ₗ[K ⊗[k] A] W),
      IsSimpleModule A V ∧ Function.Surjective f :=
  IsSimpleModule.exists_isSimpleModule_baseChange_surjective k K A W

-- The same over any field extension when `A` is finite-dimensional.
example {k K A W : Type*} [Field k] [Field K] [Algebra k K] [Ring A] [Algebra k A]
    [FiniteDimensional k A] [AddCommGroup W] [Module k W] [Module K W] [Module A W]
    [IsScalarTower k K W] [IsScalarTower k A W] [SMulCommClass K A W]
    [IsSimpleModule (K ⊗[k] A) W] :
    ∃ (V : Submodule A W) (f : K ⊗[k] V →ₗ[K ⊗[k] A] W),
      IsSimpleModule A V ∧ Function.Surjective f :=
  IsSimpleModule.exists_isSimpleModule_baseChange_surjective_of_finiteDimensional k K A W

-- A nonzero submodule generates, through `c ⊗ v ↦ c • v`.
example {k K A W : Type*} [Field k] [Field K] [Algebra k K] [Ring A] [Algebra k A]
    [AddCommGroup W] [Module k W] [Module K W] [Module A W] [IsScalarTower k K W]
    [IsScalarTower k A W] [SMulCommClass K A W] [IsSimpleModule (K ⊗[k] A) W]
    (V : Submodule A W) [Nontrivial V] :
    ∃ f : K ⊗[k] V →ₗ[K ⊗[k] A] W,
      Function.Surjective f ∧ ∀ (c : K) (v : V), f (c ⊗ₜ v) = c • (v : W) :=
  IsSimpleModule.exists_baseChange_surjective k K V
