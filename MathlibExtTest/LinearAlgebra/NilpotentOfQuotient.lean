/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.NilpotentOfQuotient
public import Mathlib.RingTheory.Nilpotent.Lemmas

/-!
# Tests for nilpotence from an invariant submodule and the quotient

Nilpotence of an endomorphism is equivalent to nilpotence on an invariant submodule and on the
quotient; for `g - 1`, unipotence can be checked on a stable submodule and the quotient.
-/

@[expose] public section

namespace MathlibExtTest.LinearAlgebra.NilpotentOfQuotient

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Nilpotence on `p` and on `M ⧸ p` together are equivalent to nilpotence, with Mathlib's
`Module.End.isNilpotent.restrict` and `Module.End.IsNilpotent.mapQ` for the converse. -/
example (f : Module.End R M) (p : Submodule R M) (hp : ∀ x ∈ p, f x ∈ p) :
    IsNilpotent f ↔ IsNilpotent (f.restrict hp) ∧ IsNilpotent (p.mapQ p f hp) :=
  ⟨fun h => ⟨Module.End.isNilpotent.restrict hp h, Module.End.IsNilpotent.mapQ hp h⟩,
    fun h => Module.End.isNilpotent_of_isNilpotent_restrict_of_isNilpotent_mapQ hp h.1 h.2⟩

/-- Unipotence of `g` is checked on a `g`-stable submodule and on the quotient. -/
example (g : Module.End R M) (p : Submodule R M) (hp : ∀ x ∈ p, (g - 1) x ∈ p)
    (h₁ : IsNilpotent ((g - 1).restrict hp)) (h₂ : IsNilpotent (p.mapQ p (g - 1) hp)) :
    IsNilpotent (g - 1) :=
  Module.End.isNilpotent_of_isNilpotent_restrict_of_isNilpotent_mapQ hp h₁ h₂

end MathlibExtTest.LinearAlgebra.NilpotentOfQuotient
