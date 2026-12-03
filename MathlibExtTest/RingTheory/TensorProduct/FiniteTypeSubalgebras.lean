/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.TensorProduct.FiniteTypeSubalgebras

/-!
# Tests for finitely generated subalgebras of a tensor product over a field
-/

@[expose] public section

namespace MathlibExtTest.RingTheory.TensorProduct.FiniteTypeSubalgebras

open _root_.TensorProduct

/-- An idempotent of `R ⊗[k] S` comes from finitely generated subalgebras. -/
example {k R S : Type} [Field k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (e : R ⊗[k] S) (he : IsIdempotentElem e) :
    ∃ (R' : Subalgebra k R) (S' : Subalgebra k S), R'.FG ∧ S'.FG ∧
      ∃ e' : R' ⊗[k] S', IsIdempotentElem e' ∧ Algebra.TensorProduct.map R'.val S'.val e' = e :=
  Algebra.TensorProduct.injective_map_val_and_exists_fg_subset_range.2.2 e he

end MathlibExtTest.RingTheory.TensorProduct.FiniteTypeSubalgebras
