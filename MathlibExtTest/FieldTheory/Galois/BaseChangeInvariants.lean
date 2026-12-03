/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.FieldTheory.Galois.BaseChangeInvariants

/-!
# Tests for Galois invariants of a base change
-/

@[expose] public section

namespace MathlibExtTest.FieldTheory.Galois.BaseChangeInvariants

open TensorProduct

/-- An element of `A ⊗[k] k'` fixed by `Gal(k'/k)` comes from `A`. -/
example {k k' A : Type} [Field k] [Field k'] [Algebra k k'] [FiniteDimensional k k']
    [IsGalois k k'] [Ring A] [Algebra k A] (x : A ⊗[k] k')
    (hx : ∀ σ : k' ≃ₐ[k] k', Algebra.TensorProduct.map (AlgHom.id k A) σ.toAlgHom x = x) :
    x ∈ Set.range (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] k') :=
  (Algebra.TensorProduct.injective_includeLeft_and_mem_range_iff_forall_map_eq.2 x).2 hx

end MathlibExtTest.FieldTheory.Galois.BaseChangeInvariants
