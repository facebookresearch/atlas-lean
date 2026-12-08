/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.SimpleModule.GaloisStable

open scoped TensorProduct TensorProduct.BaseChange

-- The characteristic polynomials on a conjugate module are conjugate.
example {k K A M : Type*} [Field k] [Field K] [Algebra k K] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module K M] [Module (K ⊗[k] A) M] [IsScalarTower K (K ⊗[k] A) M]
    [FiniteDimensional K M] (σ : K ≃ₐ[k] K) (a : A) :
    (DistribSMul.toLinearMap K (TensorProduct.BaseChange.GaloisConj A σ M)
      ((1 : K) ⊗ₜ[k] a)).charpoly =
      (DistribSMul.toLinearMap K M ((1 : K) ⊗ₜ[k] a)).charpoly.map (σ : K →+* K) :=
  TensorProduct.BaseChange.GaloisConj.charpoly_galoisConj σ M a

-- A semisimple module with characteristic polynomials over `k` is Galois-stable.
example {k K A M : Type*} [Field k] [Field K] [Algebra k K] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module K M] [Module (K ⊗[k] A) M] [IsScalarTower K (K ⊗[k] A) M]
    [FiniteDimensional K M] [IsSemisimpleModule (K ⊗[k] A) M]
    (h : ∀ a : A, (DistribSMul.toLinearMap K M ((1 : K) ⊗ₜ[k] a)).charpoly ∈
      Set.range (Polynomial.map (algebraMap k K)))
    (σ : K ≃ₐ[k] K) :
    Nonempty (M ≃ₛₗ[(TensorProduct.BaseChange.galoisRingEquiv (A := A) σ).toRingHom] M) :=
  IsSemisimpleModule.exists_galoisSemilinearEquiv_of_charpoly_mem h σ
