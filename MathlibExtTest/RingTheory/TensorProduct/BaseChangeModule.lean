/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.TensorProduct.BaseChangeModule

open scoped TensorProduct TensorProduct.BaseChange

-- The action of `c ⊗ a` on `c' ⊗ x`.
example {k K A S : Type*} [Field k] [Field K] [Algebra k K] [Ring A] [Algebra k A]
    [AddCommGroup S] [Module A S] [Module k S] [IsScalarTower k A S] (a : A) (x : S) (c : K) :
    ((1 : K) ⊗ₜ[k] a) • (c ⊗ₜ[k] x : K ⊗[k] S) = c ⊗ₜ (a • x) := by
  simp

-- The base change is a `K`-linear module over `K ⊗[k] A`.
example {k K A S : Type*} [Field k] [Field K] [Algebra k K] [Ring A] [Algebra k A]
    [AddCommGroup S] [Module A S] [Module k S] [IsScalarTower k A S] :
    IsScalarTower K (K ⊗[k] A) (K ⊗[k] S) :=
  inferInstance

-- The elements `1 ⊗ a` span.
example {k K A : Type*} [Field k] [Field K] [Algebra k K] [Ring A] [Algebra k A] :
    Submodule.span K ((fun a : A => (1 : K) ⊗ₜ[k] a) '' Set.univ) = ⊤ :=
  TensorProduct.BaseChange.span_one_tmul k K A Submodule.span_univ
