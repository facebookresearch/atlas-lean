/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.WeakNullstellensatz
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Tests for the weak Nullstellensatz

Over an algebraic closure, every proper ideal of `k[X₁, X₂]` has a common zero; in particular a
nonconstant polynomial generating a proper ideal has a zero.
-/

namespace MathlibExtTest.RingTheory.WeakNullstellensatz

open MetaMathlibExt MvPolynomial

example (k : Type*) [Field k] (I : Ideal (MvPolynomial (Fin 2) (AlgebraicClosure k)))
    (hI : I ≠ ⊤) : ∃ a : Fin 2 → AlgebraicClosure k, ∀ f ∈ I, eval a f = 0 :=
  exists_eval_eq_zero_of_ne_top 2 I hI

example (k : Type*) [Field k] [IsAlgClosed k] (f : MvPolynomial (Fin 3) k)
    (hf : Ideal.span {f} ≠ ⊤) : ∃ a : Fin 3 → k, eval a f = 0 := by
  obtain ⟨a, ha⟩ := exists_eval_eq_zero_of_ne_top 3 _ hf
  exact ⟨a, ha f (Ideal.subset_span rfl)⟩

end MathlibExtTest.RingTheory.WeakNullstellensatz
