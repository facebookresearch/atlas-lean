/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Algebra.Ring.Action.Basic

namespace MetaMathlibExt

@[expose] public section

/-- **Rings of sequences indexed by a monoid.** For a monoid `M` and a commutative ring `R`,
the full function ring `M → R`, with pointwise operations, carries an action by ring
endomorphisms given by `(m • x) ℓ = x (ℓ * m)`. Thus the identity shift fixes every sequence,
and the shift by `m₁ * m₂` is the shift by `m₂` followed by the shift by `m₁`.

Taking the multiplicative wrappers of the additive monoids `ℕ`, `ℤ`, `ℕ × ℕ` and `ℤ × ℤ`
gives one-sided, two-sided and grid sequences with the successor or coordinate shifts.
Taking the free monoid on a finite alphabet gives functions on words, shifted by appending
the shifting word on the right.

Source: Gleb Pogudin, Thomas Scanlon and Michael Wibmer, *Solving difference equations in
sequences: universality and undecidability*, Forum of Mathematics, Sigma 8 (2020), e33,
https://doi.org/10.1017/fms.2020.14; arXiv:1909.03239v2, Section 2, Examples 2.2, 2.7–2.9. -/
public theorem_wanted exists_sequence_mulSemiringAction (M R : Type*) [Monoid M] [CommRing R] :
    ∃ A : MulSemiringAction M (M → R),
      letI := A
      ∀ (m : M) (x : M → R) (ℓ : M), (m • x) ℓ = x (ℓ * m)

end

end MetaMathlibExt
