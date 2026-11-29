/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.SimpleModule.BaseChangeSeparation

open scoped TensorProduct TensorProduct.BaseChange

-- No nonzero module is a quotient of submodules of both base changes.
example {k K A S S' T : Type*} [Field k] [Field K] [Algebra k K] [Ring A] [Algebra k A]
    [AddCommGroup S] [Module A S] [Module k S] [IsScalarTower k A S] [FiniteDimensional k S]
    [IsSimpleModule A S] [AddCommGroup S'] [Module A S'] [Module k S'] [IsScalarTower k A S']
    [FiniteDimensional k S'] [IsSimpleModule A S'] (h : IsEmpty (S ≃ₗ[A] S'))
    [AddCommGroup T] [Module (K ⊗[k] A) T]
    (f : (⊤ : Submodule (K ⊗[k] A) (K ⊗[k] S)) →ₗ[K ⊗[k] A] T) (hf : Function.Surjective f)
    (f' : (⊤ : Submodule (K ⊗[k] A) (K ⊗[k] S')) →ₗ[K ⊗[k] A] T)
    (hf' : Function.Surjective f') :
    Subsingleton T :=
  IsSimpleModule.subsingleton_of_surjective_baseChange k K h ⊤ ⊤ f hf f' hf'
