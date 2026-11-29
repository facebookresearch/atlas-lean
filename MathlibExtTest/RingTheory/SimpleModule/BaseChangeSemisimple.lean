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

-- `σ ⊗ id` is semilinear over `σ ⊗ id` on `K ⊗[k] A`.
example {k K A V : Type*} [Field k] [Field K] [Algebra k K] [Ring A] [Algebra k A]
    [AddCommGroup V] [Module A V] [Module k V] [IsScalarTower k A V] (σ : K ≃ₐ[k] K)
    (c c' : K) (a : A) (v : V) :
    TensorProduct.BaseChange.galoisSemilinear (A := A) σ ((c ⊗ₜ[k] a) • (c' ⊗ₜ[k] v)) =
      (σ c ⊗ₜ[k] a) • (σ c' ⊗ₜ[k] v) := by
  rw [map_smulₛₗ, TensorProduct.BaseChange.galoisSemilinear_tmul]
  simp

-- `σ ⊗ id` on `K ⊗[k] A`, on a pure tensor.
example {k K A : Type*} [Field k] [Field K] [Algebra k K] [Ring A] [Algebra k A]
    (σ : K ≃ₐ[k] K) (c : K) (a : A) :
    TensorProduct.BaseChange.galoisRingEquiv (A := A) σ (c ⊗ₜ[k] a) = σ c ⊗ₜ a := by
  simp

-- The Galois action preserves the radical.
example {k K A V : Type*} [Field k] [Field K] [Algebra k K] [Ring A] [Algebra k A]
    [AddCommGroup V] [Module A V] [Module k V] [IsScalarTower k A V] (σ : K ≃ₐ[k] K)
    {x : K ⊗[k] V} (hx : x ∈ Module.jacobson (K ⊗[k] A) (K ⊗[k] V)) :
    TensorProduct.BaseChange.galoisSemilinear (A := A) σ x ∈
      Module.jacobson (K ⊗[k] A) (K ⊗[k] V) :=
  TensorProduct.BaseChange.galoisSemilinear_mem_jacobson σ hx
