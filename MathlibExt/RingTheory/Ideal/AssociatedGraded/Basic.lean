/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


-- Author: @toskua, Avocado
module

public import MathlibExt.RingTheory.Ideal.AdicAssociatedGraded

/-!
# Associated graded pieces and initial forms

For an ideal `I` in a commutative ring `R`, the degree-`n` piece is `I^n/I^(n+1)`, represented
as the quotient of the module `I^n` by `I • ⊤` inside that module. The associated graded ring
is the direct sum of these pieces over `n : ℕ`.

The `R`-linear initial-form map sends `x : I^n` to its quotient class. It is surjective, and
its value is zero exactly when the underlying element of `R` lies in `I^(n+1)`.

Reference: Atiyah and Macdonald, *Introduction to Commutative Algebra*, Chapter 10.
-/

@[expose] public section

set_option autoImplicit false

open scoped DirectSum

namespace Ideal

universe u

variable {R : Type u} [CommRing R]

/-- For an ideal `I` in a commutative ring `R` and every `n : ℕ`, the map `adicSymbol I n : I^n →
I^n/I^(n+1)` is surjective. Every element of the degree-`n` piece is the quotient class of an
element of `I^n`. -/
theorem adicSymbol_surjective (I : Ideal R) (n : ℕ) :
    Function.Surjective (adicSymbol I n) :=
  Submodule.mkQ_surjective _

/-- For an ideal `I` in a commutative ring `R`, `n : ℕ`, and `x : (I^n : Ideal R)`, the equation
`adicSymbol I n x = 0` holds if and only if `(x : R) ∈ I^(n+1)`. -/
theorem adicSymbol_eq_zero_iff (I : Ideal R) (n : ℕ)
    (x : (I ^ n : Ideal R)) :
    adicSymbol I n x = 0 ↔ (x : R) ∈ I ^ (n + 1) := by
  rw [adicSymbol_apply, Submodule.Quotient.mk_eq_zero]
  simp [Submodule.mem_smul_top_iff, pow_succ']

end Ideal
