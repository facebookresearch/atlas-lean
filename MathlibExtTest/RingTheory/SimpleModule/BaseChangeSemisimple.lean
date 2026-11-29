/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.SimpleModule.BaseChangeSemisimple

open scoped TensorProduct TensorProduct.BaseChange

-- The extension of scalars of a semisimple module along a finite Galois extension is semisimple.
example {k K A V : Type*} [Field k] [Field K] [Algebra k K] [FiniteDimensional k K]
    [IsGalois k K] [Ring A] [Algebra k A] [AddCommGroup V] [Module A V] [Module k V]
    [IsScalarTower k A V] [FiniteDimensional k V] [IsSemisimpleModule A V] :
    IsSemisimpleModule (K ⊗[k] A) (K ⊗[k] V) :=
  IsSemisimpleModule.baseChange k K

-- The Galois action on a pure tensor.
example {k K A V : Type*} [Field k] [Field K] [Algebra k K] [Ring A] [Algebra k A]
    [AddCommGroup V] [Module A V] [Module k V] [IsScalarTower k A V] (σ : K ≃ₐ[k] K) (c : K)
    (v : V) :
    TensorProduct.BaseChange.galoisSemilinear (A := A) σ (c ⊗ₜ[k] v) = σ c ⊗ₜ v :=
  TensorProduct.BaseChange.galoisSemilinear_tmul σ c v
