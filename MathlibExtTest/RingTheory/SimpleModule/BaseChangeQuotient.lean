/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.SimpleModule.BaseChangeQuotient

open scoped TensorProduct TensorProduct.BaseChange

-- The action of `c ⊗ a` on a module with commuting actions.
example {k K A W : Type*} [CommRing k] [CommRing K] [Algebra k K] [Ring A] [Algebra k A]
    [AddCommGroup W] [Module k W] [Module K W] [Module A W] [IsScalarTower k K W]
    [IsScalarTower k A W] [SMulCommClass A K W] (c : K) (a : A) (w : W) :
    (c ⊗ₜ[k] a) • w = c • a • w := by
  simp

-- A simple module over `K ⊗[k] A` is a quotient of the base change of a simple `A`-module.
example {k K A W : Type*} [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [Ring A]
    [Algebra k A] [AddCommGroup W] [Module k W] [Module K W] [Module A W] [IsScalarTower k K W]
    [IsScalarTower k A W] [SMulCommClass A K W] [FiniteDimensional K W]
    [IsSimpleModule (K ⊗[k] A) W] :
    ∃ (V : Submodule A W) (f : K ⊗[k] V →ₗ[K ⊗[k] A] W),
      IsSimpleModule A V ∧ Function.Surjective f :=
  IsSimpleModule.exists_isSimpleModule_baseChange_surjective k K
