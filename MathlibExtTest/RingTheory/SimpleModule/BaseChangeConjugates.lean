/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.SimpleModule.BaseChangeConjugates

open scoped TensorProduct TensorProduct.BaseChange

-- Two simple constituents of the extension of scalars of a simple module are Galois conjugate.
example {k K A V : Type*} [Field k] [Field K] [Algebra k K] [FiniteDimensional k K]
    [IsGalois k K] [Ring A] [Algebra k A] [AddCommGroup V] [Module A V] [Module k V]
    [IsScalarTower k A V] [FiniteDimensional k V] [IsSimpleModule A V]
    (W W' : Submodule (K ⊗[k] A) (K ⊗[k] V)) [IsSimpleModule (K ⊗[k] A) W]
    [IsSimpleModule (K ⊗[k] A) W'] :
    ∃ σ : K ≃ₐ[k] K,
      Nonempty (W ≃ₛₗ[(TensorProduct.BaseChange.galoisRingEquiv (A := A) σ).toRingHom] W') :=
  IsSimpleModule.exists_semilinearEquiv_of_baseChange W W'

-- The conjugates of a nonzero submodule span.
example {k K A V : Type*} [Field k] [Field K] [Algebra k K] [FiniteDimensional k K]
    [IsGalois k K] [Ring A] [Algebra k A] [AddCommGroup V] [Module A V] [Module k V]
    [IsScalarTower k A V] [IsSimpleModule A V] (W : Submodule (K ⊗[k] A) (K ⊗[k] V))
    (hW : W ≠ ⊥) :
    ⨆ σ : K ≃ₐ[k] K,
      W.map (TensorProduct.BaseChange.galoisSemilinearEquiv (A := A) (V := V) σ).toLinearMap = ⊤ :=
  TensorProduct.BaseChange.iSup_map_galoisSemilinearEquiv_eq_top W hW
