/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.SimpleModule.MultiplicityOneBaseChange

open scoped TensorProduct TensorProduct.BaseChange

-- Endomorphisms of the extension of scalars of a simple module over a finite field commute.
example {k K A V : Type*} [Field k] [Finite k] [Field K] [Algebra k K] [FiniteDimensional k K]
    [Ring A] [Algebra k A] [AddCommGroup V] [Module A V] [Module k V] [IsScalarTower k A V]
    [FiniteDimensional k V] [IsSimpleModule A V] (f g : Module.End (K ⊗[k] A) (K ⊗[k] V)) :
    f * g = g * f :=
  (IsSimpleModule.commute_end_baseChange k K f g).eq

-- No simple module occurs twice in a semisimple extension of scalars.
example {k K A V W : Type*} [Field k] [Finite k] [Field K] [Algebra k K] [FiniteDimensional k K]
    [Ring A] [Algebra k A] [AddCommGroup V] [Module A V] [Module k V] [IsScalarTower k A V]
    [FiniteDimensional k V] [IsSimpleModule A V] [IsSemisimpleModule (K ⊗[k] A) (K ⊗[k] V)]
    [AddCommGroup W] [Module (K ⊗[k] A) W] [IsSimpleModule (K ⊗[k] A) W]
    (φ : W × W →ₗ[K ⊗[k] A] K ⊗[k] V) : ¬ Function.Injective φ := fun hφ =>
  have := IsSimpleModule.subsingleton_of_injective_prod_baseChange k K φ hφ
  have := IsSimpleModule.nontrivial (K ⊗[k] A) W
  not_subsingleton W ‹_›
